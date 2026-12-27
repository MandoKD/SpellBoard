/*
 * Copyright (C) 2013 The Android Open Source Project
 * modified
 * SPDX-License-Identifier: Apache-2.0 AND GPL-3.0-only
 */

package helium314.keyboard.latin.inputlogic;

import static helium314.keyboard.latin.common.SuggestionSpanUtilsKt.getTextWithSuggestionSpan;

import android.graphics.Color;
import android.os.Build;
import android.os.SystemClock;
import android.text.InputType;
import android.text.SpannableString;
import android.text.Spanned;
import android.text.TextUtils;
import android.text.style.BackgroundColorSpan;
import android.text.style.SuggestionSpan;
import android.view.KeyCharacterMap;
import android.view.KeyEvent;
import android.view.inputmethod.CorrectionInfo;
import android.view.inputmethod.EditorInfo;

import androidx.annotation.NonNull;
import androidx.annotation.Nullable;

import helium314.keyboard.compat.AppWorkarounds;
import helium314.keyboard.event.Event;
import helium314.keyboard.event.InputTransaction;
import helium314.keyboard.keyboard.Keyboard;
import helium314.keyboard.keyboard.KeyboardElement;
import helium314.keyboard.keyboard.KeyboardLayoutSet;
import helium314.keyboard.keyboard.KeyboardSwitcher;
import helium314.keyboard.keyboard.emoji.EmojiSearchActivity;
import helium314.keyboard.keyboard.emoji.RecentEmojis;
import helium314.keyboard.keyboard.internal.keyboard_parser.floris.KeyCode;
import helium314.keyboard.latin.CapsMode;
import helium314.keyboard.latin.InputStyle;
import helium314.keyboard.latin.common.CoordinateUtils;
import helium314.keyboard.latin.dictionary.Dictionary;
import helium314.keyboard.latin.DictionaryFacilitator;
import helium314.keyboard.latin.LastComposedWord;
import helium314.keyboard.latin.LatinIME;
import helium314.keyboard.latin.NgramContext;
import helium314.keyboard.latin.RichInputConnection;
import helium314.keyboard.latin.SingleDictionaryFacilitator;
import helium314.keyboard.latin.WordComposer;
import helium314.keyboard.latin.common.Constants;
import helium314.keyboard.latin.common.InputPointers;
import helium314.keyboard.latin.common.StringUtils;
import helium314.keyboard.latin.common.StringUtilsKt;
import helium314.keyboard.latin.common.SuggestionSpanUtilsKt;
import helium314.keyboard.latin.define.DebugFlags;
import helium314.keyboard.latin.settings.Settings;
import helium314.keyboard.latin.settings.SettingsValues;
import helium314.keyboard.latin.settings.SpacingAndPunctuations;
import helium314.keyboard.latin.suggestions.PunctuationSuggestions;
import helium314.keyboard.latin.suggestions.Suggest;
import helium314.keyboard.latin.suggestions.Suggest.OnGetSuggestedWordsCallback;
import helium314.keyboard.latin.suggestions.SuggestedWords;
import helium314.keyboard.latin.suggestions.SuggestedWordInfo;
import helium314.keyboard.latin.suggestions.SuggestionStripViewAccessor;
import helium314.keyboard.latin.utils.AsyncResultHolder;
import helium314.keyboard.latin.utils.GestureDataGatheringKt;
import helium314.keyboard.latin.utils.InputTypeUtils;
import helium314.keyboard.latin.utils.IntentUtils;
import helium314.keyboard.latin.utils.Log;
import helium314.keyboard.latin.utils.BackgroundGatheringCache;
import helium314.keyboard.latin.utils.RecapitalizeMode;
import helium314.keyboard.latin.utils.RecapitalizeStatus;
import helium314.keyboard.latin.utils.ScriptUtils;
import helium314.keyboard.latin.utils.StatsUtils;
import helium314.keyboard.latin.utils.TextAtCursor;
import helium314.keyboard.latin.utils.TextPlacement;
import helium314.keyboard.latin.utils.TimestampKt;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.List;
import java.util.Locale;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;

/**
 * This class manages the input logic.
 */
public final class InputLogic {
    private static final String TAG = InputLogic.class.getSimpleName();
    private static final char INLINE_EMOJI_SEARCH_MARKER = ':';
    private static final int[] EMPTY_CODE_POINTS = new int[0];

    // TODO : Remove this member when we can.
    final LatinIME mLatinIME;
    private final SuggestionStripViewAccessor mSuggestionStripViewAccessor;

    @NonNull private final InputLogicHandler mInputLogicHandler;

    // TODO : make all these fields private as soon as possible.
    // Current space state of the input method. This can be any of the above constants.
    private int mSpaceState;
    // Never null
    public SuggestedWords mSuggestedWords = SuggestedWords.getEmptyInstance();
    public Suggest mSuggest; // non-final for active gesture data gathering, revert when data gathering phase is done (end of 2026 latest)
    private DictionaryFacilitator mDictionaryFacilitator; // non-final for active gesture data gathering, revert when data gathering phase is done (end of 2026 latest)
    private SingleDictionaryFacilitator mEmojiDictionaryFacilitator;
    public void setFacilitator(DictionaryFacilitator facilitator) { // only for active gesture data gathering, remove when data gathering phase is done (end of 2026 latest)
        if (mDictionaryFacilitator == facilitator) return;
        mDictionaryFacilitator = facilitator;
        mSuggest = new Suggest(mDictionaryFacilitator);
    }

    public LastComposedWord mLastComposedWord = LastComposedWord.NOT_A_COMPOSED_WORD;
    // This has package visibility so it can be accessed from InputLogicHandler.
    /* package */ final WordComposer mWordComposer;
    public final RichInputConnection mConnection;
    private final RecapitalizeStatus mRecapitalizeStatus = new RecapitalizeStatus();

    private int mDeleteCount;
    private long mLastKeyTime;
    // todo: this is not used, so either remove it or do something with it
    public final TreeSet<Long> mCurrentlyPressedHardwareKeys = new TreeSet<>();

    // Keeps track of most recently inserted text (multi-character key) for reverting
    private String mEnteredText;

    // TODO: This boolean is persistent state and causes large side effects at unexpected times.
    // Find a way to remove it for readability.
    private boolean mIsAutoCorrectionIndicatorOn;
    private long mDoubleSpacePeriodCountdownStart;

    private boolean mJustRevertedACommit = false;

    private boolean mIsSpellingLocked = false;
    private String mSpellingTargetWord = null;
    private String mSpellingTypedWord = null;
    private String mSpellingSeparator = " ";
    private int mSpellingWordStart = -1;
    private int mSpellingWordEnd = -1;
    private boolean mIsEditingMisspelledWord = false;
    private String mEditingWordText = null;
    private int mEditingWordStart = -1;
    private int mEditingWordEnd = -1;

    private long mCursorMoveExpectedUntil = 0L;

    /**
     * Create a new instance of the input logic.
     * @param latinIME the instance of the parent LatinIME. We should remove this when we can.
     * @param suggestionStripViewAccessor an object to access the suggestion strip view.
     * @param dictionaryFacilitator facilitator for getting suggestions and updating user history
     * dictionary.
     */
    public InputLogic(final LatinIME latinIME,
            final SuggestionStripViewAccessor suggestionStripViewAccessor,
            final DictionaryFacilitator dictionaryFacilitator) {
        mLatinIME = latinIME;
        mSuggestionStripViewAccessor = suggestionStripViewAccessor;
        mWordComposer = new WordComposer();
        mConnection = new RichInputConnection(latinIME);
        mInputLogicHandler = new InputLogicHandler(mLatinIME.mHandler, this);
        mSuggest = new Suggest(dictionaryFacilitator);
        mDictionaryFacilitator = dictionaryFacilitator;
    }

    /**
     * Initializes the input logic for input in an editor.
     * <p>
     * Call this when input starts or restarts in some editor (typically, in onStartInputView).
     *
     * @param combiningSpec the combining spec string for this subtype (from extra value)
     * @param settingsValues the current settings values
     */
    public void startInput(String combiningSpec, SettingsValues settingsValues) {
        mConnection.onStartInput();
        if (!mWordComposer.getTypedWord().isEmpty()) {
            // For messaging apps that offer send button, the IME does not get the opportunity
            // to capture the last word. This block should capture those uncommitted words.
            // The timestamp at which it is captured is not accurate but close enough.
            StatsUtils.onWordCommitUserTyped(mWordComposer.getTypedWord(), mWordComposer.isBatchMode());
        }
        mWordComposer.restartCombining(combiningSpec);
        resetComposingState(true /* alsoResetLastComposedWord */);
        mDeleteCount = 0;
        mSpaceState = SpaceState.NONE;
        mRecapitalizeStatus.disable(); // Do not perform recapitalize until the cursor is moved once
        mCurrentlyPressedHardwareKeys.clear();
        mSuggestedWords = SuggestedWords.getEmptyInstance();
        // In some cases (e.g. after rotation of the device, or when scrolling the text before bringing up keyboard)
        // editorInfo.initialSelStart is not the actual cursor position, so we try using some heuristics to find the correct position.
        mConnection.tryFixIncorrectCursorPosition();
        cancelDoubleSpacePeriodCountdown();
        mInputLogicHandler.reset();
        mConnection.requestCursorUpdates(true, true);
        setInlineEmojiSearchAction(false);
        clearSpellingChallenge();
        clearEditingMisspelledWord();
    }

    /**
     * Call this when the subtype changes.
     * @param combiningSpec the spec string for the combining rules
     * @param settingsValues the current settings values
     */
    public void onSubtypeChanged(final String combiningSpec, final SettingsValues settingsValues) {
        finishInput();
        startInput(combiningSpec, settingsValues);
    }

    /**
     * Call this when the orientation changes.
     * @param settingsValues the current values of the settings.
     */
    public void onOrientationChange(final SettingsValues settingsValues) {
        // If !isComposingWord, #commitTyped() is a no-op, but still, it's better to avoid
        // the useless IPC of {begin,end}BatchEdit.
        if (mWordComposer.isComposingWord()) {
            mConnection.beginBatchEdit();
            // If we had a composition in progress, we need to commit the word so that the
            // suggestionsSpan will be added. This will allow resuming on the same suggestions
            // after rotation is finished.
            commitTyped(settingsValues, LastComposedWord.NOT_A_SEPARATOR);
            mConnection.endBatchEdit();
        }
    }

    /**
     * Clean up the input logic after input is finished.
     */
    public void finishInput() {
        if (mWordComposer.isComposingWord()) {
            mConnection.finishComposingText();
            StatsUtils.onWordCommitUserTyped(mWordComposer.getTypedWord(), mWordComposer.isBatchMode());
        }
        resetComposingState(true);
        mInputLogicHandler.reset();
        mSpaceState = SpaceState.NONE;
        clearSpellingChallenge();
        clearEditingMisspelledWord();
    }

    /**
     * React to a string input.
     * <p>
     * This is triggered by keys that input many characters at once, like the ".com" key or
     * some additional keys for example.
     *
     * @param settingsValues the current values of the settings.
     * @param event the input event containing the data.
     * @return the complete transaction object
     */
    public InputTransaction onTextInput(SettingsValues settingsValues, Event event, CapsMode keyboardCapsMode, LatinIME.UIHandler handler) {
        String rawText = event.getTextToCommit().toString();
        InputTransaction inputTransaction = new InputTransaction(settingsValues, event,
                SystemClock.uptimeMillis(), mSpaceState,
                getActualCapsMode(settingsValues, keyboardCapsMode));
        mConnection.beginBatchEdit();
        if (GestureDataGatheringKt.useBackgroundGathering && mConnection.hasSelection())
            BackgroundGatheringCache.INSTANCE.onEditSelection(mConnection.getSelectedText(0), mConnection.getTextBeforeCursor(40, 0), mConnection.getTextAfterCursor(40, 0));
        if (mWordComposer.isComposingWord()) {
            if (mWordComposer.isCursorFrontOrMiddleOfComposingWord()) {
                if (GestureDataGatheringKt.useBackgroundGathering)
                    BackgroundGatheringCache.INSTANCE.onEditWord(mWordComposer.getTypedWord());

                // stop composing, otherwise the text will end up at the end of the current word
                mConnection.finishComposingText();
                resetComposingState(false);
            } else {
                commitCurrentAutoCorrection(settingsValues, rawText, handler);
                addToHistoryIfEmoji(rawText, settingsValues); // add emoji after committing text
            }
        } else {
            addToHistoryIfEmoji(rawText, settingsValues); // add emoji before resetting, otherwise lastComposedWord is empty
            resetComposingState(true /* alsoResetLastComposedWord */);
        }
        handler.postUpdateSuggestionStrip(InputStyle.TYPING);
        final String text = performSpecificTldProcessingOnTextInput(rawText);
        if (SpaceState.PHANTOM == mSpaceState) {
            insertAutomaticSpaceIfOptionsAndTextAllow(settingsValues);
        }
        mConnection.commitText(text, 1);
        mConnection.endBatchEdit();
        // Space state must be updated before calling updateShiftState
        mSpaceState = SpaceState.NONE;
        inputTransaction.setDidAffectContents();
        inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
        return inputTransaction;
    }

    /**
     * A suggestion was picked from the suggestion strip.
     * @param settingsValues the current values of the settings.
     * @param suggestionInfo the suggestion info.
     * @param keyboardCapsMode the shift state of the keyboard, as returned by
     *     {@link helium314.keyboard.keyboard.KeyboardSwitcher#getKeyboardCapsMode()}
     * @return the complete transaction object
     */
    // Called from {@link SuggestionStripView} through the {@link SuggestionStripView#Listener}
    // interface
    public InputTransaction onPickSuggestionManually(SettingsValues settingsValues, SuggestedWordInfo suggestionInfo,
            CapsMode keyboardCapsMode, LatinIME.UIHandler handler) {
        if (mIsSpellingLocked) {
            return handleSpellingChallengePick(settingsValues, suggestionInfo, keyboardCapsMode);
        }
        if (isInlineEmojiSearchAction()) {
            deleteTextReplacedByEmoji();
        }

        SuggestedWords suggestedWords = mSuggestedWords;
        String suggestion = suggestionInfo.getWord();
        // If this is a punctuation picked from the suggestion strip, pass it to onCodeInput
        if (suggestion.length() == 1 && suggestedWords instanceof PunctuationSuggestions) {
            // We still want to log a suggestion click.
            StatsUtils.onPickSuggestionManually(mSuggestedWords, suggestionInfo, mDictionaryFacilitator);
            // Word separators are suggested before the user inputs something.
            // Rely on onCodeInput to do the complicated swapping/stripping logic consistently.
            Event event = Event.createPunctuationSuggestionPickedEvent(suggestionInfo);
            return onCodeInput(settingsValues, event, keyboardCapsMode, handler);
        }
        if (GestureDataGatheringKt.useBackgroundGathering) {
            if (mWordComposer.isBatchMode())
                // should only happen selecting different suggestion for gesture typed word
                BackgroundGatheringCache.INSTANCE.onPickSuggestionAfterGesturing(suggestionInfo, mWordComposer.getTypedWord());
            else
                BackgroundGatheringCache.INSTANCE.onPickSuggestion(suggestionInfo, mWordComposer.getTypedWord());
        }

        Event event = Event.createSuggestionPickedEvent(suggestionInfo);
        InputTransaction inputTransaction = new InputTransaction(settingsValues, event,
            SystemClock.uptimeMillis(), mSpaceState, keyboardCapsMode);
        // Manual pick affects the contents of the editor, so we take note of this. It's important
        // for the sequence of language switching.
        inputTransaction.setDidAffectContents();
        mConnection.beginBatchEdit();
        if (SpaceState.PHANTOM == mSpaceState && suggestion.length() > 0
                // In the batch input mode, a manually picked suggested word should just replace
                // the current batch input text and there is no need for a phantom space.
                && !mWordComposer.isBatchMode()
                // when a commit was reverted and user chose a different suggestion, we don't want
                // to insert a space before the picked word
                && !mJustRevertedACommit) {
            final int firstChar = Character.codePointAt(suggestion, 0);
            if (!settingsValues.isWordSeparator(firstChar)
                    || settingsValues.isUsuallyPrecededBySpace(firstChar)) {
                insertAutomaticSpaceIfOptionsAndTextAllow(settingsValues);
            }
        }
        mJustRevertedACommit = false;

        // TODO: We should not need the following branch. We should be able to take the same
        // code path as for other kinds, use commitChosenWord, and do everything normally. We will
        // however need to reset the suggestion strip right away, because we know we can't take
        // the risk of calling commitCompletion twice because we don't know how the app will react.
        if (suggestionInfo.isKindOf(SuggestedWordInfo.KIND_APP_DEFINED)) {
            mSuggestedWords = SuggestedWords.getEmptyInstance();
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
            inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
            resetComposingState(true /* alsoResetLastComposedWord */);
            mConnection.commitCompletion(suggestionInfo.getApplicationSpecifiedCompletionInfo());
            mConnection.endBatchEdit();
            return inputTransaction;
        }

        commitChosenWord(settingsValues, suggestion, suggestionInfo, LastComposedWord.COMMIT_TYPE_MANUAL_PICK, LastComposedWord.NOT_A_SEPARATOR);
        mConnection.endBatchEdit();
        // Don't allow cancellation of manual pick
        mLastComposedWord.deactivate();

        if (suggestionInfo.isEmoji()) {
            RecentEmojis.add(suggestion);
        }

        // Space state must be updated before calling updateShiftState
        if (settingsValues.mAutospaceAfterSuggestion)
            mSpaceState = SpaceState.PHANTOM;
        inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
        setInlineEmojiSearchAction(false);

        // If we're not showing the "Touch again to save", then update the suggestion strip.
        // That's going to be predictions (or punctuation suggestions), so INPUT_STYLE_NONE.
        handler.postUpdateSuggestionStrip(InputStyle.NONE);

        StatsUtils.onPickSuggestionManually(mSuggestedWords, suggestionInfo, mDictionaryFacilitator);
        StatsUtils.onWordCommitSuggestionPickedManually(suggestionInfo.getWord(), mWordComposer.isBatchMode());
        return inputTransaction;
    }

    /** indicates that the next selection update is expected to be a cursor move (though not needed for arrow keys) */
    public void setExpectCursorMove() {
        mCursorMoveExpectedUntil = SystemClock.elapsedRealtime() + 500;
    }

    private boolean mightBeExpectedCursorMove() {
        boolean isMove = mCursorMoveExpectedUntil > SystemClock.elapsedRealtime();
        mCursorMoveExpectedUntil = 0L;
        return isMove;
    }

    /**
     * Consider an update to the cursor position. Evaluate whether this update has happened as
     * part of normal typing or whether it was an explicit cursor move by the user. In any case,
     * do the necessary adjustments.
     * @param oldSelStart old selection start
     * @param oldSelEnd old selection end
     * @param newSelStart new selection start
     * @param newSelEnd new selection end
     * @param settingsValues the current values of the settings.
     * @return whether the cursor has moved as a result of user interaction.
     */
    public boolean onUpdateSelection(int oldSelStart, int oldSelEnd, int newSelStart,
             int newSelEnd, int composingSpanStart, int composingSpanEnd, SettingsValues settingsValues) {
        boolean expectCursorMove = mightBeExpectedCursorMove(); // reset the timer
        if (mConnection.isBelatedExpectedUpdate(oldSelStart, newSelStart, oldSelEnd, newSelEnd, composingSpanStart, composingSpanEnd)) {
            // return whether we expect a user-initiated explicit cursor move (i.e. not as result of other input, but e.g. space swipe)
            // note that arrow keys are not considered, because for them isBelatedExpectedUpdate returns false
            return expectCursorMove;
        }

        if (mIsSpellingLocked && mSpellingWordStart >= 0
                && newSelStart >= mSpellingWordStart && newSelEnd <= mSpellingWordEnd) {
            mIsEditingMisspelledWord = true;
            mEditingWordText = mSpellingTypedWord;
            mEditingWordStart = mSpellingWordStart;
            mEditingWordEnd = mSpellingWordEnd;
            clearSpellingChallenge();
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
        } else if (mIsEditingMisspelledWord && mEditingWordStart >= 0
                && (newSelStart < mEditingWordStart || newSelEnd > mEditingWordEnd)) {
            String editedWord = mEditingWordText;
            int wordStart = mEditingWordStart;
            int wordEnd = mEditingWordEnd;
            clearEditingMisspelledWord();
            if (!TextUtils.isEmpty(editedWord)
                    && checkEditedWordAndMaybeRelock(editedWord, wordStart, wordEnd, settingsValues)) {
                resetEntireInputState(newSelStart, newSelEnd, false /* clearSuggestionStrip */);
                return true;
            }
        }

        // if all text is gone, we treat it like onStartInput
        if (GestureDataGatheringKt.useBackgroundGathering && newSelStart == 0 && newSelEnd == 0 && !mConnection.hasTextAfterCursor())
            BackgroundGatheringCache.saveOrClear(mLatinIME);

        // TODO: the following is probably better done in resetEntireInputState().
        // it should only happen when the cursor moved, and the very purpose of the
        // test below is to narrow down whether this happened or not. Likewise with
        // the call to updateShiftState.
        // We set this to NONE because after a cursor move, we don't want the space
        // state-related special processing to kick in.
        mSpaceState = SpaceState.NONE;

        final boolean selectionChangedOrSafeToReset =
                oldSelStart != newSelStart || oldSelEnd != newSelEnd // selection changed
                || !mWordComposer.isComposingWord(); // safe to reset
        final boolean hasOrHadSelection = (oldSelStart != oldSelEnd || newSelStart != newSelEnd);
        final int moveAmount = newSelStart - oldSelStart;
        // As an added small gift from the framework, it happens upon rotation when there
        // is a selection that we get a wrong cursor position delivered to startInput() that
        // does not get reflected in the oldSel{Start,End} parameters to the next call to
        // onUpdateSelection. In this case, we may have set a composition, and when we're here
        // we realize we shouldn't have. In theory, in this case, selectionChangedOrSafeToReset
        // should be true, but that is if the framework had taken that wrong cursor position
        // into account, which means we have to reset the entire composing state whenever there
        // is or was a selection regardless of whether it changed or not.
        if (hasOrHadSelection || !settingsValues.needsToLookupSuggestions()
                || (selectionChangedOrSafeToReset
                        && !mWordComposer.moveCursorByAndReturnIfInsideComposingWord(moveAmount))) {
            // If we are composing a word and moving the cursor, we would want to set a
            // suggestion span for recorrection to work correctly. Unfortunately, that
            // would involve the keyboard committing some new text, which would move the
            // cursor back to where it was. Latin IME could then fix the position of the cursor
            // again, but the asynchronous nature of the calls results in this wreaking havoc
            // with selection on double tap and the like.
            // Another option would be to send suggestions each time we set the composing
            // text, but that is probably too expensive to do, so we decided to leave things
            // as is.
            // Also, we're posting a resume suggestions message, and this will update the
            // suggestions strip in a few milliseconds, so if we cleared the suggestion strip here
            // we'd have the suggestion strip noticeably janky. To avoid that, we don't clear
            // it here, which means we'll keep outdated suggestions for a split second but the
            // visual result is better.
            resetEntireInputState(newSelStart, newSelEnd, false /* clearSuggestionStrip */);
        } else {
            // resetEntireInputState calls resetCachesUponCursorMove, but forcing the
            // composition to end. But in all cases where we don't reset the entire input
            // state, we still want to tell the rich input connection about the new cursor
            // position so that it can update its caches.
            mConnection.resetCachesUponCursorMoveAndReturnSuccess(
                    newSelStart, newSelEnd, false /* shouldFinishComposition */);
        }

        // The cursor has been moved : we now accept to perform recapitalization
        mRecapitalizeStatus.enable();
        // We moved the cursor. If we are touching a word, we need to resume suggestion.
        mLatinIME.mHandler.postResumeSuggestions(true /* shouldDelay */);
        // Stop the last recapitalization, if started.
        mRecapitalizeStatus.stop();
        return true;
    }

    public boolean moveCursorByAndReturnIfInsideComposingWord(int distance) {
        return mWordComposer.moveCursorByAndReturnIfInsideComposingWord(distance);
    }

    /**
     * React to a code input. It may be a code point to insert, or a symbolic value that influences
     * the keyboard behavior.
     * <p>
     * Typically, this is called whenever a key is pressed on the software keyboard. This is not
     * the entry point for gesture input; see the onBatchInput* family of functions for this.
     *
     * @param settingsValues the current settings values.
     * @param event the event to handle.
     * @param keyboardCapsMode the current shift mode of the keyboard, as returned by
     *     {@link helium314.keyboard.keyboard.KeyboardSwitcher#getKeyboardCapsMode()}
     * @return the complete transaction object
     */
    public InputTransaction onCodeInput(SettingsValues settingsValues, @NonNull Event event,
            CapsMode keyboardCapsMode, LatinIME.UIHandler handler) {
        mJustRevertedACommit = false;
        if (mIsSpellingLocked) {
            return new InputTransaction(settingsValues, event,
                    SystemClock.uptimeMillis(), mSpaceState,
                    getActualCapsMode(settingsValues, keyboardCapsMode));
        }

        if (GestureDataGatheringKt.useBackgroundGathering && mConnection.hasSelection())
            BackgroundGatheringCache.INSTANCE.onEditSelection(mConnection.getSelectedText(0), mConnection.getTextBeforeCursor(40, 0), mConnection.getTextAfterCursor(40, 0));
        if (GestureDataGatheringKt.useBackgroundGathering && mWordComposer.isComposingWord() && mWordComposer.isCursorFrontOrMiddleOfComposingWord())
            BackgroundGatheringCache.INSTANCE.onEditWord(mWordComposer.getTypedWord());

        Event processedEvent = mWordComposer.processEvent(event);
        InputTransaction inputTransaction = new InputTransaction(settingsValues,
                processedEvent, SystemClock.uptimeMillis(), mSpaceState,
                getActualCapsMode(settingsValues, keyboardCapsMode));
        if (processedEvent.getKeyCode() != KeyCode.DELETE
                || inputTransaction.getTimestamp() > mLastKeyTime + settingsValues.mKeyLongpressTimeout) {
            mDeleteCount = 0;
        }
        mLastKeyTime = inputTransaction.getTimestamp();
        mConnection.beginBatchEdit();
        if (!mWordComposer.isComposingWord()) {
            // TODO: is this useful? It doesn't look like it should be done here, but rather after
            // a word is committed.
            mIsAutoCorrectionIndicatorOn = false;
        }

        // TODO: Consolidate the double-space period timer, mLastKeyTime, and the space state.
        if (processedEvent.getCodePoint() != Constants.CODE_SPACE) {
            cancelDoubleSpacePeriodCountdown();
        }

        Event currentEvent = processedEvent;
        while (null != currentEvent) {
            if (currentEvent.isConsumed()) {
                handleConsumedEvent(currentEvent, inputTransaction);
            } else if (currentEvent.isFunctionalKeyEvent()) {
                handleFunctionalEvent(currentEvent, inputTransaction, handler);
            } else {
                handleNonFunctionalEvent(currentEvent, inputTransaction, handler);
            }
            currentEvent = currentEvent.getNextEvent();
        }
        if (!inputTransaction.didAutoCorrect() && processedEvent.getKeyCode() != KeyCode.SHIFT
                && processedEvent.getKeyCode() != KeyCode.CAPS_LOCK
                && processedEvent.getKeyCode() != KeyCode.SYMBOL_ALPHA
                && processedEvent.getKeyCode() != KeyCode.ALPHA
                && processedEvent.getKeyCode() != KeyCode.SYMBOL)
            mLastComposedWord.deactivate();
        mConnection.endBatchEdit();
        if (mIsEditingMisspelledWord) {
            updateEditingMisspelledWordFromCursor(settingsValues);
        }
        return inputTransaction;
    }

    public void onStartBatchInput(SettingsValues settingsValues, KeyboardSwitcher keyboardSwitcher, LatinIME.UIHandler handler) {
        mInputLogicHandler.onStartBatchInput();
        handler.showGesturePreviewAndSetSuggestions(SuggestedWords.getEmptyBatchInstance(), false);
        handler.cancelUpdateSuggestionStrip();
        ++mAutoCommitSequenceNumber;

        if (GestureDataGatheringKt.useBackgroundGathering && mConnection.hasSelection())
            BackgroundGatheringCache.INSTANCE.onEditSelection(mConnection.getSelectedText(0), mConnection.getTextBeforeCursor(40, 0), mConnection.getTextAfterCursor(40, 0));
        if (GestureDataGatheringKt.useBackgroundGathering && mWordComposer.isComposingWord() && mWordComposer.isCursorFrontOrMiddleOfComposingWord())
            BackgroundGatheringCache.INSTANCE.onEditWord(mWordComposer.getTypedWord());

        mConnection.beginBatchEdit();
        if (mWordComposer.isComposingWord()) {
            if (mWordComposer.isCursorFrontOrMiddleOfComposingWord()) {
                // If we are in the middle of a recorrection, we need to commit the recorrection
                // first so that we can insert the batch input at the current cursor position.
                // We also need to unlearn the original word that is now being corrected.
                unlearnWord(mWordComposer.getTypedWord(), settingsValues, DictionaryFacilitator.UnlearnEvent.BACKSPACE);
                resetEntireInputState(mConnection.getExpectedSelectionStart(), mConnection.getExpectedSelectionEnd(), true);
            } else if (mWordComposer.isSingleLetter() && ! isInlineEmojiSearchAction()) {
                // We auto-correct the previous (typed, not gestured) string iff it's one character
                // long. The reason for this is, even in the middle of gesture typing, you'll still
                // tap one-letter words and you want them auto-corrected (typically, "i" in English
                // should become "I"). However for any longer word, we assume that the reason for
                // tapping probably is that the word you intend to type is not in the dictionary,
                // so we do not attempt to correct, on the assumption that if that was a dictionary
                // word, the user would probably have gestured instead.
                commitCurrentAutoCorrection(settingsValues, LastComposedWord.NOT_A_SEPARATOR,
                        handler);
            } else {
                commitTyped(settingsValues, LastComposedWord.NOT_A_SEPARATOR);
            }
        } else if (mConnection.hasSelection()) {
            final CharSequence selectedText = mConnection.getSelectedText(0);
            if (selectedText != null)
                // set selected text as rejected to avoid glide typing resulting in exactly the selected word again
                mWordComposer.setRejectedBatchModeSuggestion(selectedText.toString());
        }
        final int codePointBeforeCursor = mConnection.getCodePointBeforeCursor();
        if (Character.isLetterOrDigit(codePointBeforeCursor)
                || settingsValues.isUsuallyFollowedBySpace(codePointBeforeCursor)) {
            // autoShiftHasBeenOverridden is weird
            // before switching CapsMode to enum, it was CapsMode != autoCapsState
            // autoCapsState is 0 (off), 0x1000, 0x2000, 0x4000 or a combination
            // old CapsMode was 0 (off), 1, 3, 5, 7
            // meaning both were incompatible, and the check was just returning whether both were 0
            // todo: maybe adjust this?
            boolean autoShiftHasBeenOverridden =
                (keyboardSwitcher.getKeyboardCapsMode() == CapsMode.OFF) != (getCurrentAutoCapsState(settingsValues) == 0);
            if (settingsValues.mAutospaceBeforeGestureTyping)
                mSpaceState = SpaceState.PHANTOM; // influences autoCapsState
            if (!autoShiftHasBeenOverridden) {
                // When we change the space state, we need to update the shift state of the
                // keyboard unless it has been overridden manually. This is happening for example
                // after typing some letters and a period, then gesturing; the keyboard is not in
                // caps mode yet, but since a gesture is starting, it should go in caps mode,
                // unless the user explicitly said it should not.
                keyboardSwitcher.updateShiftState(getCurrentAutoCapsState(settingsValues), getCurrentRecapitalizeState());
            }
        }
        mConnection.endBatchEdit();
        mWordComposer.setCapitalizedModeAtStartComposingTime(
                getActualCapsMode(settingsValues, keyboardSwitcher.getKeyboardCapsMode()));
    }

    /* The sequence number member is only used in onUpdateBatchInput. It is increased each time
     * auto-commit happens. The reason we need this is, when auto-commit happens we trim the
     * input pointers that are held in a singleton, and to know how much to trim we rely on the
     * results of the suggestion process that is held in mSuggestedWords.
     * However, the suggestion process is asynchronous, and sometimes we may enter the
     * onUpdateBatchInput method twice without having recomputed suggestions yet, or having
     * received new suggestions generated from not-yet-trimmed input pointers. In this case, the
     * mIndexOfTouchPointOfSecondWords member will be out of date, and we must not use it lest we
     * remove an unrelated number of pointers (possibly even more than are left in the input
     * pointers, leading to a crash).
     * To avoid that, we increase the sequence number each time we auto-commit and trim the
     * input pointers, and we do not use any suggested words that have been generated with an
     * earlier sequence number.
     */
    private int mAutoCommitSequenceNumber = 1;
    public void onUpdateBatchInput(final InputPointers batchPointers) {
        mInputLogicHandler.onUpdateBatchInput(batchPointers, mAutoCommitSequenceNumber);
    }

    public void onEndBatchInput(final InputPointers batchPointers) {
        mInputLogicHandler.updateTailBatchInput(batchPointers, mAutoCommitSequenceNumber);
        ++mAutoCommitSequenceNumber;
    }

    public void onCancelBatchInput(final LatinIME.UIHandler handler) {
        mInputLogicHandler.onCancelBatchInput();
        handler.showGesturePreviewAndSetSuggestions(
                SuggestedWords.getEmptyInstance(), true /* dismissGestureFloatingPreviewText */);
    }

    // TODO: on the long term, this method should become private, but it will be difficult.
    // Especially, how do we deal with InputMethodService.onDisplayCompletions?
    public void setSuggestedWords(final SuggestedWords suggestedWords) {
        if (!suggestedWords.isEmpty()) {
            final SuggestedWordInfo suggestedWordInfo;
            if (suggestedWords.getWillAutoCorrect()) {
                suggestedWordInfo = suggestedWords.getInfo(SuggestedWords.INDEX_OF_AUTO_CORRECTION);
            } else {
                // We can't use suggestedWords.getWord(SuggestedWords.INDEX_OF_TYPED_WORD)
                // because it may differ from mWordComposer.mTypedWord.
                suggestedWordInfo = suggestedWords.getTypedWordInfo();
            }
            mWordComposer.setAutoCorrection(suggestedWordInfo);
        }
        mSuggestedWords = suggestedWords;
        final boolean newAutoCorrectionIndicator = suggestedWords.getWillAutoCorrect();

        // Put a blue underline to a word in TextView which will be auto-corrected.
        if (mIsAutoCorrectionIndicatorOn != newAutoCorrectionIndicator && mWordComposer.isComposingWord()) {
            mIsAutoCorrectionIndicatorOn = newAutoCorrectionIndicator;
            final CharSequence textWithUnderline = getTextWithUnderline(mWordComposer.getTypedWord());
            setComposingTextInternal(textWithUnderline, 1);
        }
    }

    /**
     * Handle a consumed event.
     * <p>
     * Consumed events represent events that have already been consumed, typically by the
     * combining chain.
     *
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     */
    private void handleConsumedEvent(final Event event, final InputTransaction inputTransaction) {
        // A consumed event may have text to commit and an update to the composing state, so
        // we evaluate both. With some combiners, it's possible than an event contains both
        // and we enter both of the following if clauses.
        final CharSequence textToCommit = event.getTextToCommit();
        if (!TextUtils.isEmpty(textToCommit)) {
            mConnection.commitText(textToCommit, 1);
            inputTransaction.setDidAffectContents();
        }
        if (mWordComposer.isComposingWord()) {
            // Khipro auto-space after suggestion: when user picks a suggestion and starts composing the next word,
            // insert space automatically, but skip it if the next character is punctuation (. , ; : ! ?) or word connector.
            final int codePoint = event.getCodePoint();
            final SettingsValues settingsValues = inputTransaction.getSettingsValues();
            if (SpaceState.PHANTOM == inputTransaction.getSpaceState()
                    && "bn_khipro".equals(mWordComposer.getCombiningSpec())
                    && !settingsValues.isWordConnector(codePoint)
                    && !settingsValues.isUsuallyFollowedBySpace(codePoint)) {
                insertAutomaticSpaceIfOptionsAndTextAllow(settingsValues);
                mSpaceState = SpaceState.NONE;
            }
            setComposingTextInternal(mWordComposer.getTypedWord(), 1);
            inputTransaction.setDidAffectContents();
            inputTransaction.setRequiresUpdateSuggestions();
        }
    }

    /**
     * Handle a functional key event.
     * <p>
     * A functional event is a special key, like delete, shift, emoji, or the settings key.
     * Non-special keys are those that generate a single code point.
     * This includes all letters, digits, punctuation, separators, emoji. It excludes keys that
     * manage keyboard-related stuff like shift, language switch, settings, layout switch, or
     * any key that results in multiple code points like the ".com" key.
     *
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     */
    private void handleFunctionalEvent(Event event, InputTransaction inputTransaction, LatinIME.UIHandler handler) {
        int keyCode = event.getKeyCode();
        SettingsValues sv = inputTransaction.getSettingsValues();
        if (sv.mIsLocked && KeyCode.isIsBlockedWhenLocked(keyCode)) {
            Log.w(TAG, "Blocked keycode while device was locked, this should not happen");
        }
        switch (keyCode) {
            case KeyCode.DELETE:
                handleBackspaceEvent(event, inputTransaction, false);
                // Backspace is a functional key, but it affects the contents of the editor.
                inputTransaction.setDidAffectContents();
                break;
            case KeyCode.DELETE_WORD:
                handleBackspaceEvent(event, inputTransaction, true);
                inputTransaction.setDidAffectContents();
                break;
            case KeyCode.SHIFT: {
                var keyboard = KeyboardSwitcher.getInstance().getKeyboard();
                if (keyboard != null) {
                    KeyboardElement element = keyboard.mId.getElement();
                    if (!element.isAlphabet() && element != KeyboardElement.DPAD) {
                        // recapitalization and follow-up code should only trigger for alphabet/d-pad shift, see #1256
                        break;
                    }
                }
                performRecapitalization(sv);
                inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
                inputTransaction.setRequiresUpdateSuggestions();
                if (mSpaceState == SpaceState.PHANTOM && sv.mShiftRemovesAutospace)
                    mSpaceState = SpaceState.NONE;
                break;
            }
            case KeyCode.CAPS_LOCK: {
                var keyboard = KeyboardSwitcher.getInstance().getKeyboard();
                if (keyboard == null || keyboard.mId.getElement().isAlphabet())
                    inputTransaction.setRequiresUpdateSuggestions();
                break;
            }
            case KeyCode.SETTINGS:
                mLatinIME.launchSettings();
                break;
            case KeyCode.ACTION_NEXT:
                performEditorAction(EditorInfo.IME_ACTION_NEXT);
                break;
            case KeyCode.ACTION_PREVIOUS:
                performEditorAction(EditorInfo.IME_ACTION_PREVIOUS);
                break;
            case KeyCode.LANGUAGE_SWITCH:
                handleLanguageSwitchKey();
                break;
            case KeyCode.CLIPBOARD:
                // Note: If clipboard history is enabled, switching to clipboard keyboard
                // is being handled in {@link KeyboardState#onEvent(Event,int)}.
                // If disabled, current clipboard content is committed.
                if (!sv.mClipboardHistoryEnabled) {
                    paste(mLatinIME.getCurrentInputEditorInfo().packageName);
                }
                break;
            case KeyCode.CLIPBOARD_PASTE:
                paste(mLatinIME.getCurrentInputEditorInfo().packageName);
                break;
            case KeyCode.SHIFT_ENTER:
                // todo: try using sendDownUpKeyEventWithMetaState() and remove the key code maybe
                final Event tmpEvent = Event.createSoftwareKeypressEvent(Constants.CODE_ENTER,
                        keyCode, 0, event.getX(), event.getY(), event.isKeyRepeat());
                handleNonSpecialCharacterEvent(tmpEvent, inputTransaction, handler);
                // Shift + Enter is treated as a functional key but it results in adding a new
                // line, so that does affect the contents of the editor.
                inputTransaction.setDidAffectContents();
                break;
            case KeyCode.MULTIPLE_CODE_POINTS:
                // added in the hangul branch, createEventChainFromSequence
                // this introduces issues like space being added behind cursor, or input deleting
                // a word, but the keepCursorPosition applyProcessedEvent seems to help here
                mWordComposer.applyProcessedEvent(event, true);
                break;
            case KeyCode.CLIPBOARD_SELECT_ALL:
                mConnection.selectAll();
                break;
            case KeyCode.CLIPBOARD_SELECT_WORD:
                mConnection.selectWord(sv.mSpacingAndPunctuations);
                break;
            case KeyCode.CLIPBOARD_COPY:
                mConnection.copyText(true);
                break;
            case KeyCode.CLIPBOARD_COPY_ALL:
                mConnection.copyText(false);
                break;
            case KeyCode.CLIPBOARD_CLEAR_HISTORY:
                mLatinIME.getClipboardHistoryManager().clearHistory();
                break;
            case KeyCode.CLIPBOARD_CUT:
                if (mConnection.hasSelection()) {
                    mConnection.copyText(true);
                    // fake delete keypress to remove the text
                    final Event backspaceEvent = Event.createSoftwareKeypressEvent(KeyCode.DELETE, 0,
                            event.getX(), event.getY(), event.isKeyRepeat());
                    handleBackspaceEvent(backspaceEvent, inputTransaction, false); // todo: this is unlearning the word (we should reconsider this anyway)
                    inputTransaction.setDidAffectContents();
                }
                break;
            case KeyCode.WORD_LEFT:
                sendDownUpKeyEventWithMetaState(
                    ScriptUtils.isScriptRtl(sv.mLocale.getScript()) ? KeyEvent.KEYCODE_DPAD_RIGHT : KeyEvent.KEYCODE_DPAD_LEFT,
                    KeyEvent.META_CTRL_ON | event.getMetaState());
                break;
            case KeyCode.WORD_RIGHT:
                sendDownUpKeyEventWithMetaState(
                    ScriptUtils.isScriptRtl(sv.mLocale.getScript()) ? KeyEvent.KEYCODE_DPAD_LEFT : KeyEvent.KEYCODE_DPAD_RIGHT,
                    KeyEvent.META_CTRL_ON | event.getMetaState());
                break;
            case KeyCode.MOVE_START_OF_PAGE:
                final int selectionEnd1 = mConnection.getExpectedSelectionEnd();
                final int selectionStart1 = mConnection.getExpectedSelectionStart();
                sendDownUpKeyEventWithMetaState(KeyEvent.KEYCODE_MOVE_HOME, KeyEvent.META_CTRL_ON | event.getMetaState());
                if (mConnection.getExpectedSelectionStart() == selectionStart1 && mConnection.getExpectedSelectionEnd() == selectionEnd1) {
                    // unchanged -> try a different method (necessary for compose fields)
                    final int newEnd = (event.getMetaState() & KeyEvent.META_SHIFT_MASK) != 0 ? selectionEnd1 : 0;
                    mConnection.setSelection(0, newEnd);
                }
                break;
            case KeyCode.MOVE_END_OF_PAGE:
                final int selectionStart2 = mConnection.getExpectedSelectionStart();
                final int selectionEnd2 = mConnection.getExpectedSelectionEnd();
                sendDownUpKeyEventWithMetaState(KeyEvent.KEYCODE_MOVE_END, KeyEvent.META_CTRL_ON | event.getMetaState());
                if (mConnection.getExpectedSelectionStart() == selectionStart2 && mConnection.getExpectedSelectionEnd() == selectionEnd2) {
                    // unchanged, try fallback e.g. for compose fields that don't care about ctrl + end
                    // we just move to a very large index, and hope the field is prepared to deal with this
                    // getting the actual length of the text for setting the correct position can be tricky for some apps...
                    try {
                        final int newStart = (event.getMetaState() & KeyEvent.META_SHIFT_MASK) != 0 ? selectionStart2 : Integer.MAX_VALUE;
                        mConnection.setSelection(newStart, Integer.MAX_VALUE);
                    } catch (Exception e) {
                        // better catch potential errors and just do nothing in this case
                        Log.i(TAG, "error when trying to move cursor to last position: " + e);
                    }
                }
                break;
            case KeyCode.UNDO:
                if (GestureDataGatheringKt.useBackgroundGathering)
                    BackgroundGatheringCache.INSTANCE.onUndo(mWordComposer.isComposingWord() ? mWordComposer.getTypedWord() : mLastComposedWord.mCommittedWord);
                sendDownUpKeyEventWithMetaState(KeyEvent.KEYCODE_Z, KeyEvent.META_CTRL_ON);
                break;
            case KeyCode.REDO:
                sendDownUpKeyEventWithMetaState(KeyEvent.KEYCODE_Z, KeyEvent.META_CTRL_ON | KeyEvent.META_SHIFT_ON);
                break;
            case KeyCode.SPLIT_LAYOUT:
                KeyboardSwitcher.getInstance().toggleSplitKeyboardMode();
                break;
            case KeyCode.TIMESTAMP:
                mLatinIME.onTextInput(TimestampKt.getTimestamp(mLatinIME));
                break;
            case KeyCode.EMOJI_SEARCH:
                commitTyped(sv, LastComposedWord.NOT_A_SEPARATOR);
                mLatinIME.launchEmojiSearch();
                break;
            case KeyCode.SEND_INTENT_ONE, KeyCode.SEND_INTENT_TWO, KeyCode.SEND_INTENT_THREE:
                IntentUtils.handleSendIntentKey(mLatinIME, event.getKeyCode());
            case KeyCode.IME_HIDE_UI:
                mLatinIME.requestHideSelf(0);
                break;
            case KeyCode.INLINE_EMOJI_SEARCH_DONE:
                setInlineEmojiSearchAction(false);
                inputTransaction.setRequiresUpdateSuggestions();
                break;
            case KeyCode.SYSTEM_INPUT_METHOD_PICKER:
                mLatinIME.showInputPickerDialog();
                break;
            case KeyCode.VOICE_INPUT:
                // switching to shortcut IME, shift state, keyboard,... is handled by LatinIME,
                // {@link KeyboardSwitcher#onEvent(Event)}, or {@link #onPressKey(int,int,boolean)} and {@link #onReleaseKey(int,boolean)}.
                // We need to switch to the shortcut IME. This is handled by LatinIME since the
                // input logic has no business with IME switching.
            case KeyCode.EMOJI, KeyCode.TOGGLE_ONE_HANDED_MODE, KeyCode.SWITCH_ONE_HANDED_MODE, KeyCode.TOGGLE_FLOATING_WINDOW,
                 KeyCode.KEY_REPEAT: // can be configured on main layout using !code/-11000, and we shouldn't crash on this in debug mode
                break;
            default:
                if (KeyCode.INSTANCE.isModifier(keyCode))
                    return; // continuation of previous switch case above, but modifiers are held in a separate place
                final int keyEventCode = keyCode > 0
                    ? keyCode
                    : event.getCodePoint() >= 0
                        ? KeyCode.codePointToKeyEventCode(event.getCodePoint())
                        : KeyCode.keyCodeToKeyEventCode(keyCode);
                if (keyEventCode != KeyEvent.KEYCODE_UNKNOWN) {
                    sendDownUpKeyEventWithMetaState(keyEventCode, event.getMetaState());
                    return;
                }
                if (event.getMetaState() != 0 && event.getCodePoint() >= 32) {
                    // Try handling it as normal key event, this essentially just ignore the meta state.
                    // The conversion is good, as this way we are able to use e.g. ctrl + V. But if we don't have a codePointToKeyEventCode
                    // for that key, we will just input the normal key now, e.g. ctrl + @ will (probably) do nothing, but ctrl + _ will input _
                    // Maybe we should just return instead?
                    handleNonFunctionalEvent(event, inputTransaction, handler);
                    return;
                }
                // unknown event
                Log.e(TAG, "unknown event, key code: "+keyCode+", codepoint "+event.getCodePoint()+", meta: "+event.getMetaState());
                if (DebugFlags.DEBUG_ENABLED)
                    throw new RuntimeException("Unknown event");
        }
    }

    /**
     * Handle an event that is not a functional event.
     * <p>
     * These events are generally events that cause input, but in some cases they may do other
     * things like trigger an editor action.
     *
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     */
    private void handleNonFunctionalEvent(final Event event, final InputTransaction inputTransaction, final LatinIME.UIHandler handler) {
        inputTransaction.setDidAffectContents();
        if (event.getCodePoint() == Constants.CODE_ENTER) {
            final EditorInfo editorInfo = getCurrentInputEditorInfo();
            final int imeOptionsActionId = InputTypeUtils.getImeOptionsActionIdFromEditorInfo(editorInfo);
            if (InputTypeUtils.IME_ACTION_CUSTOM_LABEL == imeOptionsActionId) {
                // Either we have an actionLabel and we should performEditorAction with
                // actionId regardless of its value.
                performEditorAction(editorInfo.actionId);
            } else if (EditorInfo.IME_ACTION_NONE != imeOptionsActionId) {
                // We didn't have an actionLabel, but we had another action to execute.
                // EditorInfo.IME_ACTION_NONE explicitly means no action. In contrast,
                // EditorInfo.IME_ACTION_UNSPECIFIED is the default value for an action, so it
                // means there should be an action and the app didn't bother to set a specific
                // code for it - presumably it only handles one. It does not have to be treated
                // in any specific way: anything that is not IME_ACTION_NONE should be sent to
                // performEditorAction.
                performEditorAction(imeOptionsActionId);
            } else {
                // No action label, and the action from imeOptions is NONE: this is a regular
                // enter key that should input a carriage return.
                handleNonSpecialCharacterEvent(event, inputTransaction, handler);
            }
        } else {
            handleNonSpecialCharacterEvent(event, inputTransaction, handler);
        }
    }

    /**
     * Handle inputting a code point to the editor.
     * <p>
     * Non-special keys are those that generate a single code point.
     * This includes all letters, digits, punctuation, separators, emoji. It excludes keys that
     * manage keyboard-related stuff like shift, language switch, settings, layout switch, or
     * any key that results in multiple code points like the ".com" key.
     *
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     */
    private void handleNonSpecialCharacterEvent(final Event event,
            final InputTransaction inputTransaction,
            final LatinIME.UIHandler handler) {
        final int codePoint = event.getCodePoint();
        mSpaceState = SpaceState.NONE;
        final SettingsValues sv = inputTransaction.getSettingsValues();

        // wrap / unwrap selected text in codepoint pairs
        if (!mWordComposer.isComposingWord() && mConnection.hasSelection()) { // we should never be composing when something is selected
            final int pairedCodepoint = sv.mSpacingAndPunctuations.getSecondInSymbolPair(codePoint);
            if (pairedCodepoint != Constants.NOT_A_CODE) {
                wrapSelection(codePoint, pairedCodepoint);
                inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
                return;
            }
        }

        // don't treat separators as for handling URLs and similar
        //  otherwise it would work too, but whenever a separator is entered, the word is not selected
        //  until the next character is entered, and the word is added to history
        //  -> the changing selection would be confusing, and adding partial URLs to history is probably bad
        if (Character.getType(codePoint) == Character.OTHER_SYMBOL
                || (Character.getType(codePoint) == Character.UNASSIGNED && StringUtils.mightBeEmoji(codePoint)) // outdated java doesn't detect some emojis
                || (sv.isWordSeparator(codePoint)
                    && (Character.isWhitespace(codePoint) // whitespace is always a separator
                        || !textBeforeCursorMayBeUrlOrSimilar(sv, false) // if text before is not URL or similar, it's a separator
                        || (codePoint == '/' && mWordComposer.lastChar() == '/') // break composing at 2 consecutive slashes
                    )
                )
        ) {
            handleSeparatorEvent(event, inputTransaction, handler);
            addToHistoryIfEmoji(StringUtils.newSingleCodePointString(codePoint), sv);
        } else {
            if (SpaceState.PHANTOM == inputTransaction.getSpaceState()) {
                if (mWordComposer.isCursorFrontOrMiddleOfComposingWord()) {
                    // If we are in the middle of a recorrection, we need to commit the recorrection
                    // first so that we can insert the character at the current cursor position.
                    // We also need to unlearn the original word that is now being corrected.
                    unlearnWord(mWordComposer.getTypedWord(), sv, DictionaryFacilitator.UnlearnEvent.BACKSPACE);
                    resetEntireInputState(mConnection.getExpectedSelectionStart(),
                            mConnection.getExpectedSelectionEnd(), true /* clearSuggestionStrip */);
                } else {
                    commitTyped(sv, LastComposedWord.NOT_A_SEPARATOR);
                }
            }
            handleNonSeparatorEvent(event, sv, inputTransaction);
        }
    }

    /**
     * Handle a non-separator.
     * @param event The event to handle.
     * @param settingsValues The current settings values.
     * @param inputTransaction The transaction in progress.
     */
    private void handleNonSeparatorEvent(final Event event, final SettingsValues settingsValues,
            final InputTransaction inputTransaction) {
        final int codePoint = event.getCodePoint();
        // TODO: refactor this method to stop flipping isComposingWord around all the time, and
        // make it shorter (possibly cut into several pieces). Also factor
        // handleNonSpecialCharacterEvent which has the same name as other handle* methods but is
        // not the same.
        boolean isComposingWord = mWordComposer.isComposingWord();
        mWordComposer.unsetBatchMode(); // relevant in case we continue a batch word with normal typing

        // if we continue directly after a sometimesWordConnector, restart suggestions for the whole word
        // (only with URL detection and suggestions enabled)
        if (settingsValues.mUrlDetectionEnabled && settingsValues.needsToLookupSuggestions()
                && !isComposingWord && SpaceState.NONE == inputTransaction.getSpaceState()
                && settingsValues.mSpacingAndPunctuations.isSometimesWordConnector(mConnection.getCodePointBeforeCursor())
                // but not if there are two consecutive sometimesWordConnectors (e.g. "...bla")
                && !settingsValues.mSpacingAndPunctuations.isSometimesWordConnector(mConnection.getCharBeforeBeforeCursor())
                // and not if there is no letter before the separator
                && mConnection.hasLetterBeforeLastSpaceBeforeCursor()
        ) {
            // todo: this needs to be improved
            CharSequence text = mConnection.textBeforeCursorUntilLastWhitespaceOrDoubleSlash();
            isComposingWord = true;
            restartSuggestions(new TextAtCursor(text, "").getAsWord());
        }
        // TODO: remove isWordConnector() and use isUsuallyFollowedBySpace() instead.
        // See onStartBatchInput() to see how to do it.
        if (SpaceState.PHANTOM == inputTransaction.getSpaceState()
                && !settingsValues.isWordConnector(codePoint)
                && !settingsValues.isUsuallyFollowedBySpace(codePoint) // only relevant in rare cases
        ) {
            if (isComposingWord) {
                // Sanity check
                throw new RuntimeException("Should not be composing here");
            }
            insertAutomaticSpaceIfOptionsAndTextAllow(settingsValues);
        }

        if (mWordComposer.isCursorInFrontOfComposingWord()) {
            // we add something in front of the composing word, this is likely for adding something
            // and not for a correction
            // keep composing and don't unlearn word in this case
            resetEntireInputState(mConnection.getExpectedSelectionStart(), mConnection.getExpectedSelectionEnd(), false);
            isComposingWord = false;
        } else if (mWordComposer.isCursorFrontOrMiddleOfComposingWord()) {
            // If we are in the middle of a recorrection, we need to commit the recorrection
            // first so that we can insert the character at the current cursor position.
            // We also need to unlearn the original word that is now being corrected.
            unlearnWord(mWordComposer.getTypedWord(), inputTransaction.getSettingsValues(), DictionaryFacilitator.UnlearnEvent.BACKSPACE);
            resetEntireInputState(mConnection.getExpectedSelectionStart(), mConnection.getExpectedSelectionEnd(), true);
            isComposingWord = false;
        }
        // We want to find out whether to start composing a new word with this character. If so,
        // we need to reset the composing state and switch isComposingWord. The order of the
        // tests is important for good performance.
        // We only start composing if we're not already composing.
        if (!isComposingWord
        // We only start composing if this is a word code point. Essentially that means it's a
        // a letter or a word connector.
                && settingsValues.isWordCodePoint(codePoint)
        // We never go into composing state if suggestions are not requested.
                && settingsValues.needsToLookupSuggestions() &&
        // In languages with spaces, we only start composing a word when we are not already
        // in the middle or at the end of a word. In languages without spaces, the above conditions are sufficient.
        // NOTE: If the InputConnection is slow, we skip the text-after-cursor check since it
        // can incur a very expensive getTextAfterCursor() lookup, potentially making the
        // keyboard UI slow and non-responsive.
        // TODO: Cache the text after the cursor so we don't need to go to the InputConnection
        // each time. We are already doing this for getTextBeforeCursor().
                (!settingsValues.mSpacingAndPunctuations.mCurrentLanguageHasSpaces
                        || !mConnection.isCursorTouchingWord(settingsValues.mSpacingAndPunctuations,
                                !mConnection.hasSlowInputConnection() /* checkTextAfter */)
                        || isCursorAtStartOrAfterSeparator(settingsValues))) {
            // Reset entirely the composing state anyway, then start composing a new word unless
            // the character is a word connector. The idea here is, word connectors are not
            // separators and they should be treated as normal characters, except in the first
            // position where they should not start composing a word.
            isComposingWord = !settingsValues.mSpacingAndPunctuations.isWordConnector(codePoint);
            // Here we don't need to reset the last composed word. It will be reset
            // when we commit this one, if we ever do; if on the other hand we backspace
            // it entirely and resume suggestions on the previous word, we'd like to still
            // have touch coordinates for it.
            resetComposingState(false /* alsoResetLastComposedWord */);
        }

        enterInlineEmojiSearchIfNeeded(codePoint, settingsValues);

        if (isComposingWord) {
            mWordComposer.applyProcessedEvent(event);
            // If it's the first letter, make note of auto-caps state
            if (mWordComposer.isSingleLetter()) {
                mWordComposer.setCapitalizedModeAtStartComposingTime(inputTransaction.getShiftState());
            }
            setComposingTextInternal(getTextWithUnderline(mWordComposer.getTypedWord()), 1);
        } else {
            final boolean swapWeakSpace = tryStripSpaceAndReturnWhetherShouldSwapInstead(event, inputTransaction);

            if (swapWeakSpace && trySwapSwapperAndSpace(event, inputTransaction)) {
                mSpaceState = SpaceState.WEAK;
            } else if ((settingsValues.mInputAttributes.mInputType & InputType.TYPE_MASK_CLASS) != InputType.TYPE_CLASS_TEXT
                    && codePoint >= '0' && codePoint <= '9') {
                // weird issue when committing text: https://github.com/HeliBorg/HeliBoard/issues/585
                // but at the same time we don't always want to do it for numbers because it might interfere with url detection
                // todo: consider always using sendDownUpKeyEvent for non-text-inputType
                sendDownUpKeyEvent(codePoint - '0' + KeyEvent.KEYCODE_0);
            } else {
                mConnection.commitCodePoint(codePoint);
            }
        }
        inputTransaction.setRequiresUpdateSuggestions();
    }

    private boolean isCursorAtStartOrAfterSeparator(SettingsValues settingsValues) {
        var codePointBeforeCursor = mConnection.getCodePointBeforeCursor();
        return codePointBeforeCursor == Constants.NOT_A_CODE
                || settingsValues.mSpacingAndPunctuations.isWordSeparator(codePointBeforeCursor);
    }

    /**
     * Handle input of a separator code point.
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     */
    private void handleSeparatorEvent(final Event event, final InputTransaction inputTransaction,
            final LatinIME.UIHandler handler) {
        final int codePoint = event.getCodePoint();
        final SettingsValues settingsValues = inputTransaction.getSettingsValues();
        final boolean wasComposingWord = mWordComposer.isComposingWord();
        // We avoid sending spaces in languages without spaces if we were composing.
        final boolean shouldAvoidSendingCode = Constants.CODE_SPACE == codePoint
                && !settingsValues.mSpacingAndPunctuations.mCurrentLanguageHasSpaces
                && wasComposingWord;

        if (mWordComposer.isCursorFrontOrMiddleOfComposingWord()) {
            // If we are in the middle of a recorrection, we need to commit the recorrection
            // first so that we can insert the separator at the current cursor position.
            // We also need to unlearn the original word that is now being corrected.
            unlearnWord(mWordComposer.getTypedWord(), inputTransaction.getSettingsValues(), DictionaryFacilitator.UnlearnEvent.BACKSPACE);
            resetEntireInputState(mConnection.getExpectedSelectionStart(),
                    mConnection.getExpectedSelectionEnd(), true /* clearSuggestionStrip */);
        }
        // isComposingWord() may have changed since we stored wasComposing
        if (mWordComposer.isComposingWord()) {
            if (isSpellingChallengeTrigger(codePoint)
                    && !isInlineEmojiSearchAction()
                    && !shouldAvoidSendingCode) {
                if (handler.hasPendingUpdateSuggestions() || mSuggestedWords == null || mSuggestedWords.isEmpty()) {
                    handler.cancelUpdateSuggestionStrip();
                    performUpdateSuggestionStripSync(settingsValues, InputStyle.TYPING);
                }
                String typedWord = mWordComposer.getTypedWord();
                String correction = findSpellingCorrection(typedWord, mSuggestedWords);
                if (correction == null && (mSuggestedWords == null || mSuggestedWords.isEmpty())) {
                    SuggestedWords directWords = getSuggestedWordsDirectlyForSpelling(typedWord, settingsValues);
                    if (directWords != null && !directWords.isEmpty()) {
                        mSuggestedWords = directWords;
                        correction = findSpellingCorrection(typedWord, directWords);
                    }
                }
                if (correction != null) {
                    final String separator = StringUtils.newSingleCodePointString(codePoint);
                    commitTyped(settingsValues, separator);
                    mConnection.commitCodePoint(codePoint);
                    startSpellingChallenge(typedWord, correction, separator, settingsValues);
                    inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
                    return;
                }
            }
            if (settingsValues.mAutoCorrectEnabled && ! isInlineEmojiSearchAction()) {
                final String separator = shouldAvoidSendingCode ? LastComposedWord.NOT_A_SEPARATOR
                        : StringUtils.newSingleCodePointString(codePoint);
                commitCurrentAutoCorrection(settingsValues, separator, handler);
                inputTransaction.setDidAutoCorrect();
            } else {
                commitTyped(settingsValues, StringUtils.newSingleCodePointString(codePoint));
            }
        }

        final boolean swapWeakSpace = tryStripSpaceAndReturnWhetherShouldSwapInstead(event, inputTransaction);

        final boolean isInsideDoubleQuoteOrAfterDigit = Constants.CODE_DOUBLE_QUOTE == codePoint
                && mConnection.isInsideDoubleQuoteOrAfterDigit();

        final boolean needsPrecedingSpace;
        if (SpaceState.PHANTOM != inputTransaction.getSpaceState()) {
            needsPrecedingSpace = false;
        } else if (Constants.CODE_DOUBLE_QUOTE == codePoint) {
            // Double quotes behave like they are usually preceded by space iff we are
            // not inside a double quote or after a digit.
            needsPrecedingSpace = !isInsideDoubleQuoteOrAfterDigit;
        } else if (settingsValues.mSpacingAndPunctuations.isClusteringSymbol(codePoint)
                && settingsValues.mSpacingAndPunctuations.isClusteringSymbol(
                        mConnection.getCodePointBeforeCursor())) {
            needsPrecedingSpace = false;
        } else {
            needsPrecedingSpace = settingsValues.isUsuallyPrecededBySpace(codePoint) || StringUtilsKt.isEmoji(codePoint);
        }

        if (needsPrecedingSpace) {
            insertAutomaticSpaceIfOptionsAndTextAllow(settingsValues);
        }

        if (tryPerformDoubleSpacePeriod(event, inputTransaction)) {
            mSpaceState = SpaceState.DOUBLE;
            inputTransaction.setRequiresUpdateSuggestions();
            StatsUtils.onDoubleSpacePeriod();
        } else if (swapWeakSpace && trySwapSwapperAndSpace(event, inputTransaction)) {
            mSpaceState = SpaceState.SWAP_PUNCTUATION;
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
        } else if (Constants.CODE_SPACE == codePoint) {
            if (!(mSuggestedWords instanceof PunctuationSuggestions)) {
                mSpaceState = SpaceState.WEAK;
            }

            startDoubleSpacePeriodCountdown(inputTransaction);
            if (wasComposingWord || mSuggestedWords.isEmpty()) {
                inputTransaction.setRequiresUpdateSuggestions();
            }

            if (!shouldAvoidSendingCode) {
                mConnection.commitCodePoint(codePoint);
            }
        } else {
            if (SpaceState.PHANTOM == inputTransaction.getSpaceState()
                    && (settingsValues.isUsuallyFollowedBySpace(codePoint) || isInsideDoubleQuoteOrAfterDigit)) {
                // If we are in phantom space state, and the user presses a separator, we want to
                // stay in phantom space state so that the next keypress has a chance to add the
                // space. For example, if I type "Good dat", pick "day" from the suggestion strip
                // then insert a comma and go on to typing the next word, I want the space to be
                // inserted automatically before the next word, the same way it is when I don't
                // input the comma. Also when closing a quote the phantom state should be preserved.
                // The case is a little different if the separator is a space stripper. Such a
                // separator does not normally need a space on the right (that's the difference
                // between swappers and strippers), so we should not stay in phantom space state if
                // the separator is a stripper. Hence the additional test above.
                mSpaceState = SpaceState.PHANTOM;
            } else {
                // mSpaceState is still SpaceState.NONE, but some characters should typically
                // be followed by space. Set phantom space state for such characters if the user
                // enabled the setting and was not composing a word. The latter avoids setting
                // phantom space state when typing decimal numbers, with the drawback of not
                // setting phantom space state after ending a sentence with a non-word.
                // A double quote behaves like it's usually followed by space if we're inside
                // a double quote.
                if (wasComposingWord
                        && settingsValues.mAutospaceAfterPunctuation
                        && (settingsValues.isUsuallyFollowedBySpace(codePoint) || isInsideDoubleQuoteOrAfterDigit)) {
                    mSpaceState = SpaceState.PHANTOM;
                }
            }

            enterInlineEmojiSearchIfNeeded(codePoint, settingsValues);

            mConnection.commitCodePoint(codePoint);

            if (isInlineEmojiSearchAction()) {
                inputTransaction.setRequiresUpdateSuggestions();
            } else {
                // Set punctuation right away. onUpdateSelection will fire but tests whether it is
                // already displayed or not, so it's okay.
                mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
            }
        }

        inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
    }

    /**
     * Handle a press on the backspace key.
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     */
    private void handleBackspaceEvent(Event event, InputTransaction inputTransaction, boolean deleteWord) {
        mSpaceState = SpaceState.NONE;
        mDeleteCount++;
        SettingsValues sv = inputTransaction.getSettingsValues();

        // In many cases after backspace, we need to update the shift state. Normally we need
        // to do this right away to avoid the shift state being out of date in case the user types
        // backspace then some other character very fast. However, in the case of backspace key
        // repeat, this can lead to flashiness when the cursor flies over positions where the
        // shift state should be updated, so if this is a key repeat, we update after a small delay.
        // Then again, even in the case of a key repeat, if the cursor is at start of text, it
        // can't go any further back, so we can update right away even if it's a key repeat.
        final int shiftUpdateKind = event.isKeyRepeat() && mConnection.getExpectedSelectionStart() > 0
                ? InputTransaction.SHIFT_UPDATE_LATER
                : InputTransaction.SHIFT_UPDATE_NOW;
        inputTransaction.requireShiftUpdate(shiftUpdateKind);

        if (mWordComposer.isCursorFrontOrMiddleOfComposingWord()) {
            // If we are in the middle of a recorrection, we need to commit the recorrection
            // first so that we can remove the character at the current cursor position.
            // We also need to unlearn the original word that is now being corrected.
            unlearnWord(mWordComposer.getTypedWord(), sv, DictionaryFacilitator.UnlearnEvent.BACKSPACE);
            resetEntireInputState(mConnection.getExpectedSelectionStart(),
                    mConnection.getExpectedSelectionEnd(), true /* clearSuggestionStrip */);
            // When we exit this if-clause, mWordComposer.isComposingWord() will return false.
        }
        if (mWordComposer.isComposingWord()) {
            if (mWordComposer.isBatchMode()) {
                final String rejectedSuggestion = mWordComposer.getTypedWord();
                if (GestureDataGatheringKt.useBackgroundGathering)
                    BackgroundGatheringCache.INSTANCE.onRejectedSuggestion(rejectedSuggestion);
                mWordComposer.reset();
                mWordComposer.setRejectedBatchModeSuggestion(rejectedSuggestion);
                if (!TextUtils.isEmpty(rejectedSuggestion)) {
                    unlearnWord(rejectedSuggestion, sv, DictionaryFacilitator.UnlearnEvent.REJECTION);
                }
                StatsUtils.onBackspaceWordDelete(rejectedSuggestion.length());
            } else {
                if (GestureDataGatheringKt.useBackgroundGathering)
                    BackgroundGatheringCache.INSTANCE.removeLast(mWordComposer.getTypedWord());
                if (deleteWord) {
                    int length = mWordComposer.size();
                    mWordComposer.reset();
                    StatsUtils.onBackspaceWordDelete(length);
                } else {
                    mWordComposer.applyProcessedEvent(event);
                    StatsUtils.onBackspacePressed(1);
                }
            }
            if (mWordComposer.isComposingWord()) {
                setComposingTextInternal(getTextWithUnderline(mWordComposer.getTypedWord()), 1);
            } else {
                mConnection.commitText("", 1);
            }
            updateInlineEmojiSearch();
            inputTransaction.setRequiresUpdateSuggestions();
            return;
        }
        if (mLastComposedWord.canRevertCommit() && sv.mBackspaceRevertsAutocorrect) {
            String lastComposedWord = mLastComposedWord.mTypedWord;
            revertCommit(inputTransaction);
            StatsUtils.onRevertAutoCorrect();
            StatsUtils.onWordCommitUserTyped(lastComposedWord, mWordComposer.isBatchMode());
            // Restart suggestions when backspacing into a reverted word. This is required for
            // the final corrected word to be learned, as learning only occurs when suggestions
            // are active.
            restartSuggestionsAfterDelete(inputTransaction);
            return;
        }
        if (SpaceState.DOUBLE == inputTransaction.getSpaceState()) {
            cancelDoubleSpacePeriodCountdown();
            if (mConnection.revertDoubleSpacePeriod(sv.mSpacingAndPunctuations)) {
                // No need to reset mSpaceState, it has already be done (that's why we
                // receive it as a parameter)
                inputTransaction.setRequiresUpdateSuggestions();
                mWordComposer.setCapitalizedModeAtStartComposingTime(CapsMode.OFF);
                StatsUtils.onRevertDoubleSpacePeriod();
                return;
            }
        } else if (SpaceState.SWAP_PUNCTUATION == inputTransaction.getSpaceState()) {
            if (mConnection.revertSwapPunctuation()) {
                StatsUtils.onRevertSwapPunctuation();
                // Likewise
                return;
            }
        }

        // No cancelling of commit/double space/swap: we have a regular backspace.
        // We should backspace one char and restart suggestion if at the end of a word.
        if (mConnection.hasSelection()) {
            // If there is a selection, remove it.
            // We also need to unlearn the selected text.
            CharSequence selection = mConnection.getSelectedText(0);
            if (!TextUtils.isEmpty(selection)) {
                unlearnWord(selection.toString(), sv, DictionaryFacilitator.UnlearnEvent.BACKSPACE);
            }
            int numCharsDeleted = mConnection.getExpectedSelectionEnd() - mConnection.getExpectedSelectionStart();
            mConnection.setSelection(mConnection.getExpectedSelectionEnd(), mConnection.getExpectedSelectionEnd());
            mConnection.deleteTextBeforeCursor(numCharsDeleted);
            StatsUtils.onBackspaceSelectedText(numCharsDeleted);
            restartSuggestionsAfterDelete(inputTransaction);
            return;
        }

        boolean hasUnlearnedWordBeingDeleted = false;
        // There is no selection, just delete one character.
        if (sv.mInputAttributes.isTypeNull()
                || Constants.NOT_A_CURSOR_POSITION == mConnection.getExpectedSelectionEnd()) {
            // There are three possible reasons to send a key event: either the field has
            // type TYPE_NULL, in which case the keyboard should send events, or we are
            // running in backward compatibility mode, or we don't know the cursor position.
            // Before Jelly bean, the keyboard would simulate a hardware keyboard event on
            // pressing enter or delete. This is bad for many reasons (there are race
            // conditions with commits) but some applications are relying on this behavior.
            // As for the case where we don't know the cursor position, it can happen
            // because of bugs in the framework. But the framework should know, so the next
            // best thing is to leave it to whatever it thinks is best.
            sendDownUpKeyEvent(KeyEvent.KEYCODE_DEL);
            int totalDeletedLength = 1;
            if (mDeleteCount > Constants.DELETE_ACCELERATE_AT) {
                // If this is an accelerated (i.e., double) deletion, then we need to
                // consider unlearning here because we may have already reached
                // the previous word, and will lose it after next deletion.
                hasUnlearnedWordBeingDeleted |= unlearnWordBeingDeleted(sv);
                sendDownUpKeyEvent(KeyEvent.KEYCODE_DEL);
                totalDeletedLength++;
            }
            StatsUtils.onBackspacePressed(totalDeletedLength);
        } else {
            int codePointBeforeCursor = mConnection.getCodePointBeforeCursor();
            if (codePointBeforeCursor == Constants.NOT_A_CODE) {
                // HACK for backward compatibility with broken apps that haven't realized
                // yet that hardware keyboards are not the only way of inputting text.
                // Nothing to delete before the cursor. We should not do anything, but many
                // broken apps expect something to happen in this case so that they can
                // catch it and have their broken interface react. If you need the keyboard
                // to do this, you're doing it wrong -- please fix your app.
                //  To make this more interesting, web browsers, and apps that are basically
                // browsers under the hood, in many cases don't understand "deleteSurroundingText".
                // So we try to send a backspace keypress instead.
                if ((sv.mInputAttributes.mInputType & InputType.TYPE_MASK_VARIATION)
                        == InputType.TYPE_TEXT_VARIATION_WEB_EDIT_TEXT)
                    sendDownUpKeyEvent(KeyEvent.KEYCODE_DEL);
                else mConnection.deleteTextBeforeCursor(1);
                return;
            }
            int lengthToDelete = deleteWord
                ? mConnection.getWordLengthBeforeCursor(sv.mSpacingAndPunctuations)
                : mConnection.getGraphemeLengthBeforeCursor();
            mConnection.deleteTextBeforeCursor(lengthToDelete);
            int totalDeletedLength = lengthToDelete;
            if (mDeleteCount > Constants.DELETE_ACCELERATE_AT) {
                // If this is an accelerated (i.e., double) deletion, then we need to
                // consider unlearning here because we may have already reached
                // the previous word, and will lose it after next deletion.
                hasUnlearnedWordBeingDeleted |= unlearnWordBeingDeleted(sv);
                int codePointBeforeCursorToDeleteAgain = mConnection.getCodePointBeforeCursor();
                if (codePointBeforeCursorToDeleteAgain != Constants.NOT_A_CODE) {
                    int lengthToDeleteAgain = deleteWord
                        ? mConnection.getWordLengthBeforeCursor(sv.mSpacingAndPunctuations)
                        : mConnection.getGraphemeLengthBeforeCursor();
                    mConnection.deleteTextBeforeCursor(lengthToDeleteAgain);
                    totalDeletedLength += lengthToDeleteAgain;
                }
            }
            StatsUtils.onBackspacePressed(totalDeletedLength);
        }
        if (!hasUnlearnedWordBeingDeleted) {
            // Consider unlearning the word being deleted (if we have not done so already).
            unlearnWordBeingDeleted(inputTransaction.getSettingsValues());
        }
        restartSuggestionsAfterDelete(inputTransaction);
    }

    private void restartSuggestionsAfterDelete(InputTransaction inputTransaction) {
        if (mConnection.hasSlowInputConnection()) {
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
        } else if (inputTransaction.getSettingsValues().needsToLookupSuggestions()
            && inputTransaction.getSettingsValues().mSpacingAndPunctuations.mCurrentLanguageHasSpacesOrWordIterator) {
            restartSuggestionsOnWordTouchedByCursor(inputTransaction.getSettingsValues());
        }
    }

    private String getWordAtCursor(SettingsValues settingsValues) {
        if (!mConnection.hasSelection()
                && settingsValues.needsToLookupSuggestions()
                && settingsValues.mSpacingAndPunctuations.mCurrentLanguageHasSpacesOrWordIterator) {
            TextAtCursor text = mConnection.getTextAtCursor();
            if (text != null) {
                return text.getWordAtCursor(settingsValues.mSpacingAndPunctuations).getWord().toString();
            }
        }
        return "";
    }

    boolean unlearnWordBeingDeleted(SettingsValues settingsValues) {
        if (mConnection.hasSlowInputConnection()) {
            Log.w(TAG, "Skipping unlearning due to slow InputConnection.");
            return false;
        }
        // If we just started backspacing to delete a previous word (but have not
        // entered the composing state yet), unlearn the word.
        // TODO: Consider tracking whether or not this word was typed by the user.
        if (!mConnection.isCursorFollowedByWordCharacter(settingsValues.mSpacingAndPunctuations)) {
            String wordBeingDeleted = getWordAtCursor(settingsValues);
            if (!TextUtils.isEmpty(wordBeingDeleted)) {
                unlearnWord(wordBeingDeleted, settingsValues, DictionaryFacilitator.UnlearnEvent.BACKSPACE);
                return true;
            }
        }
        return false;
    }

    void unlearnWord(String word, SettingsValues settingsValues, DictionaryFacilitator.UnlearnEvent event) {
        NgramContext ngramContext = mConnection.getNgramContextFromNthPreviousWord(settingsValues.mSpacingAndPunctuations, 2);
        long timeStampInSeconds = TimeUnit.MILLISECONDS.toSeconds(System.currentTimeMillis());
        mDictionaryFacilitator.unlearnFromUserHistory(word, ngramContext, timeStampInSeconds, event);
    }

    /**
     * Handle a press on the language switch key (the "globe key")
     */
    private void handleLanguageSwitchKey() {
        mLatinIME.switchToNextSubtype();
    }

    /**
     * Swap a space with a space-swapping punctuation sign.
     * <p>
     * This method will check that there are two characters before the cursor and that the first
     * one is a space before it does the actual swapping.
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     * @return true if the swap has been performed, false if it was prevented by preliminary checks.
     */
    private boolean trySwapSwapperAndSpace(final Event event,
            final InputTransaction inputTransaction) {
        final int codePointBeforeCursor = mConnection.getCodePointBeforeCursor();
        if (Constants.CODE_SPACE != codePointBeforeCursor) {
            return false;
        }
        mConnection.deleteTextBeforeCursor(1);
        final String text = event.getTextToCommit() + " ";
        mConnection.commitText(text, 1);
        inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
        return true;
    }

    /*
     * Strip a trailing space if necessary and returns whether it's a swap weak space situation.
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     * @return whether we should swap the space instead of removing it.
     */
    private boolean tryStripSpaceAndReturnWhetherShouldSwapInstead(final Event event,
            final InputTransaction inputTransaction) {
        final int codePoint = event.getCodePoint();
        if (codePoint == INLINE_EMOJI_SEARCH_MARKER && mEmojiDictionaryFacilitator != null) {
            // Avoid interfering with inline emoji search
            return false;
        }

        final boolean isFromSuggestionStrip = event.isSuggestionStripPress();
        if (Constants.CODE_ENTER == codePoint &&
                SpaceState.SWAP_PUNCTUATION == inputTransaction.getSpaceState()) {
            mConnection.removeTrailingSpace();
            return false;
        }
        if ((SpaceState.WEAK == inputTransaction.getSpaceState()
                || SpaceState.SWAP_PUNCTUATION == inputTransaction.getSpaceState())
                && isFromSuggestionStrip) {
            if (inputTransaction.getSettingsValues().isUsuallyPrecededBySpace(codePoint)) {
                return false;
            }
            if (inputTransaction.getSettingsValues().isUsuallyFollowedBySpace(codePoint)) {
                return true;
            }
            mConnection.removeTrailingSpace();
        }
        return false;
    }

    public void startDoubleSpacePeriodCountdown(final InputTransaction inputTransaction) {
        mDoubleSpacePeriodCountdownStart = inputTransaction.getTimestamp();
    }

    public void cancelDoubleSpacePeriodCountdown() {
        mDoubleSpacePeriodCountdownStart = 0;
    }

    public boolean isDoubleSpacePeriodCountdownActive(final InputTransaction inputTransaction) {
        return inputTransaction.getTimestamp() - mDoubleSpacePeriodCountdownStart
                < inputTransaction.getSettingsValues().mDoubleSpacePeriodTimeout;
    }

    /**
     * Apply the double-space-to-period transformation if applicable.
     * <p>
     * The double-space-to-period transformation means that we replace two spaces with a
     * period-space sequence of characters. This typically happens when the user presses space
     * twice in a row quickly.
     * This method will check that the double-space-to-period is active in settings, that the
     * two spaces have been input close enough together, that the typed character is a space
     * and that the previous character allows for the transformation to take place. If all of
     * these conditions are fulfilled, this method applies the transformation and returns true.
     * Otherwise, it does nothing and returns false.
     *
     * @param event The event to handle.
     * @param inputTransaction The transaction in progress.
     * @return true if we applied the double-space-to-period transformation, false otherwise.
     */
    private boolean tryPerformDoubleSpacePeriod(final Event event,
            final InputTransaction inputTransaction) {
        // Check the setting, the typed character and the countdown. If any of the conditions is
        // not fulfilled, return false.
        if (!inputTransaction.getSettingsValues().mUseDoubleSpacePeriod
                || Constants.CODE_SPACE != event.getCodePoint()
                || !isDoubleSpacePeriodCountdownActive(inputTransaction)) {
            return false;
        }
        // We only do this when we see one space and an accepted code point before the cursor.
        // The code point may be a surrogate pair but the space may not, so we need 3 chars.
        final CharSequence lastTwo = mConnection.getTextBeforeCursor(3, 0);
        if (null == lastTwo) return false;
        final int length = lastTwo.length();
        if (length < 2) return false;
        if (lastTwo.charAt(length - 1) != Constants.CODE_SPACE) {
            return false;
        }
        // We know there is a space in pos -1, and we have at least two chars. If we have only two
        // chars, isSurrogatePairs can't return true as charAt(1) is a space, so this is fine.
        final int firstCodePoint = Character.isSurrogatePair(lastTwo.charAt(0), lastTwo.charAt(1))
                        ? Character.codePointAt(lastTwo, length - 3)
                        : lastTwo.charAt(length - 2);
        if (canBeFollowedByDoubleSpacePeriod(firstCodePoint)) {
            cancelDoubleSpacePeriodCountdown();
            mConnection.deleteTextBeforeCursor(1);
            final String textToInsert = inputTransaction.getSettingsValues().mSpacingAndPunctuations
                    .mSentenceSeparatorAndSpace;
            mConnection.commitText(textToInsert, 1);
            inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
            inputTransaction.setRequiresUpdateSuggestions();
            return true;
        }
        return false;
    }

    /**
     * Returns whether this code point can be followed by the double-space-to-period transformation.
     * <p>
     * See #maybeDoubleSpaceToPeriod for details.
     * Generally, most word characters can be followed by the double-space-to-period transformation,
     * while most punctuation can't. Some punctuation however does allow for this to take place
     * after them, like the closing parenthesis for example.
     *
     * @param codePoint the code point after which we may want to apply the transformation
     * @return whether it's fine to apply the transformation after this code point.
     */
    private static boolean canBeFollowedByDoubleSpacePeriod(final int codePoint) {
        // TODO: This should probably be language-dependant...
        return Character.isLetterOrDigit(codePoint)
                || codePoint == Constants.CODE_SINGLE_QUOTE
                || codePoint == Constants.CODE_DOUBLE_QUOTE
                || codePoint == Constants.CODE_CLOSING_PARENTHESIS
                || codePoint == Constants.CODE_CLOSING_SQUARE_BRACKET
                || codePoint == Constants.CODE_CLOSING_CURLY_BRACKET
                || codePoint == Constants.CODE_CLOSING_ANGLE_BRACKET
                || codePoint == Constants.CODE_PLUS
                || codePoint == Constants.CODE_PERCENT
                || Character.getType(codePoint) == Character.OTHER_SYMBOL;
    }

    /**
     * Performs a recapitalization event.
     * @param settingsValues The current settings values.
     */
    private void performRecapitalization(SettingsValues settingsValues) {
        if (!mConnection.hasSelection() || !mRecapitalizeStatus.isEnabled()) {
            return; // No selection or recapitalize is disabled for now
        }
        int selectionStart = mConnection.getExpectedSelectionStart();
        int selectionEnd = mConnection.getExpectedSelectionEnd();
        int numCharsSelected = selectionEnd - selectionStart;
        if (numCharsSelected > Constants.MAX_CHARACTERS_FOR_RECAPITALIZATION
                || numCharsSelected < -Constants.MAX_CHARACTERS_FOR_RECAPITALIZATION) {
            // We bail out if we have too many characters for performance reasons. We don't want
            // to suck possibly multiple-megabyte data.
            return;
        }
        // If we have a recapitalize in progress, use it; otherwise, start a new one.
        if (!mRecapitalizeStatus.isStarted()
                || !mRecapitalizeStatus.isSetAt(selectionStart, selectionEnd)) {
            CharSequence selectedText = mConnection.getSelectedText(0 /* flags, 0 for no styles */);
            if (TextUtils.isEmpty(selectedText)) return; // Race condition with the input connection
            mRecapitalizeStatus.start(selectedText.toString(), selectionStart, settingsValues.mLocale,
                    settingsValues.mSpacingAndPunctuations.mSortedWordSeparators);
        }
        mConnection.finishComposingText();
        mRecapitalizeStatus.rotate();
        mConnection.setSelection(selectionEnd, selectionEnd);
        mConnection.deleteTextBeforeCursor(numCharsSelected);
        TextPlacement replacement = mRecapitalizeStatus.textReplacement();
        mConnection.commitText(replacement.text, 0);
        mConnection.setSelection(replacement.startPosition, replacement.endPosition());
    }

    private void performAdditionToUserHistoryDictionary(final SettingsValues settingsValues,
            final String suggestion, @NonNull final NgramContext ngramContext) {
        // For addition to user history we want suggestions (even if just for autocorrect) or a gestured word.
        // That's to avoid unintended additions in some sensitive fields, or fields that
        // expect to receive non-words.
        if ((!settingsValues.needsToLookupSuggestions() && !mWordComposer.isBatchMode()) || TextUtils.isEmpty(suggestion))
            return;
        boolean wasAutoCapitalized = mWordComposer.wasAutoCapitalized() && !mWordComposer.isMostlyCaps();
        String word = StringUtilsKt.stripTrailingSeparatorsAndConnectors(suggestion, settingsValues.mSpacingAndPunctuations);
        if (settingsValues.mIncognitoModeEnabled) {
            // don't add to history, but still adjust confidences
            // otherwise incognito input fields can be very annoying when the wrong language is active
            mDictionaryFacilitator.adjustConfidences(word, wasAutoCapitalized);
            return;
        }
        if (mConnection.hasSlowInputConnection()) {
            // Since we don't unlearn when the user backspaces on a slow InputConnection,
            // turn off learning to guard against adding typos that the user later deletes.
            Log.w(TAG, "Skipping learning due to slow InputConnection.");
            // but we still want to adjust confidences for multilingual typing
            mDictionaryFacilitator.adjustConfidences(word, wasAutoCapitalized);
            return;
        }
        final int timeStampInSeconds = (int)TimeUnit.MILLISECONDS.toSeconds(System.currentTimeMillis());
        mDictionaryFacilitator.addToUserHistory(word, wasAutoCapitalized, ngramContext,
                timeStampInSeconds, settingsValues.mBlockPotentiallyOffensive);
    }

    private void addToHistoryIfEmoji(final String text, final SettingsValues settingsValues) {
        if (mLastComposedWord == LastComposedWord.NOT_A_COMPOSED_WORD // we want a last composed word, also to avoid storing consecutive emojis
            || mWordComposer.isComposingWord() // emoji will be part of the word in this case, better do nothing
            || !settingsValues.mBigramPredictionEnabled // this is only for next word suggestions, so they need to be enabled
            || settingsValues.mIncognitoModeEnabled
            || !settingsValues.needsToLookupSuggestions()
            || !StringUtilsKt.isEmoji(text)
            || mConnection.hasSlowInputConnection()
        ) return;
        mLastComposedWord = LastComposedWord.NOT_A_COMPOSED_WORD; // avoid storing consecutive emojis

        // commit emoji to dictionary, so it ends up in history and can be suggested as next word
        mDictionaryFacilitator.addToUserHistory(
            text,
            false,
            mConnection.getNgramContextFromNthPreviousWord(settingsValues.mSpacingAndPunctuations, 2),
            (int) TimeUnit.MILLISECONDS.toSeconds(System.currentTimeMillis()),
            settingsValues.mBlockPotentiallyOffensive
        );
    }

    public void performUpdateSuggestionStripSync(SettingsValues settingsValues, InputStyle inputStyle) {
        if (mIsSpellingLocked) {
            return;
        }
        long startTimeMillis = 0;
        if (DebugFlags.DEBUG_ENABLED) {
            startTimeMillis = SystemClock.elapsedRealtime();
            Log.d(TAG, "performUpdateSuggestionStripSync()");
        }
        // Check if we have a suggestion engine attached.
        if (!settingsValues.needsToLookupSuggestions()) {
            if (mWordComposer.isComposingWord()) {
                Log.w(TAG, "Called updateSuggestionsOrPredictions but suggestions were not "
                        + "requested!");
            }
            // Clear the suggestions strip.
            mSuggestionStripViewAccessor.setSuggestions(SuggestedWords.getEmptyInstance());
            return;
        }

        if (!mWordComposer.isComposingWord() && !settingsValues.mBigramPredictionEnabled) {
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
            return;
        }

        AsyncResultHolder<SuggestedWords> holder = new AsyncResultHolder<>("Suggest");
        TextAtCursor textAtCursor = mConnection.getTextAtCursor(); // get it now, because in callback we time out (thread issue with InputConnection?)
        String typedWordString = mWordComposer.getTypedWord(); // get it now, because in edge cases it might have changed by the time we execute the callback
        mInputLogicHandler.getSuggestedWords(() -> getSuggestedWords(
            inputStyle, textAtCursor, SuggestedWords.NOT_A_SEQUENCE_NUMBER,
            suggestedWords -> {
                SuggestedWordInfo typedWordInfo = new SuggestedWordInfo(
                    typedWordString, "", SuggestedWordInfo.MAX_SCORE, SuggestedWordInfo.KIND_TYPED,
                    Dictionary.DICTIONARY_USER_TYPED, SuggestedWordInfo.NOT_AN_INDEX, SuggestedWordInfo.NOT_A_CONFIDENCE, null
                );
                // Show new suggestions if we have at least one. Otherwise keep the old
                // suggestions with the new typed word. Exception: if the length of the
                // typed word is <= 1 (after a deletion typically) we clear old suggestions.
                if (suggestedWords.size() > 1 || typedWordString.length() <= 1) {
                    holder.set(suggestedWords);
                } else {
                    holder.set(retrieveOlderSuggestions(typedWordInfo, mSuggestedWords));
                }
            }
        ));
        // This line may cause the current thread to wait.
        final SuggestedWords suggestedWords = holder.get(null,
                Constants.GET_SUGGESTED_WORDS_TIMEOUT);
        if (suggestedWords != null) {
            // Keep suggestions and auto-correction updated in the background for the spelling challenge,
            // but keep the strip blank while typing (except for inline emoji search).
            setSuggestedWords(suggestedWords);
            if (isInlineEmojiSearchAction()) {
                mSuggestionStripViewAccessor.setSuggestions(suggestedWords);
                if (!suggestedWords.isEmpty() && settingsValues.mSuggestionsEnabled) {
                    mSuggestionStripViewAccessor.showSuggestionStrip();
                }
            } else {
                mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
            }
        }
        if (DebugFlags.DEBUG_ENABLED) {
            long runTimeMillis = SystemClock.elapsedRealtime() - startTimeMillis;
            Log.d(TAG, "performUpdateSuggestionStripSync() : " + runTimeMillis + " ms to finish");
        }
    }

    /**
     * Check if the cursor is touching a word. If so, restart suggestions on this word, else
     * do nothing.
     *
     * @param settingsValues the current values of the settings.
     */
    public void restartSuggestionsOnWordTouchedByCursor(SettingsValues settingsValues) {
        // HACK: We may want to special-case some apps that exhibit bad behavior in case of
        // recorrection. This is a temporary, stopgap measure that will be removed later.
        // TODO: remove this.
        if (!settingsValues.mSpacingAndPunctuations.mCurrentLanguageHasSpacesOrWordIterator
                // If no suggestions are requested, don't try restarting suggestions.
                || !settingsValues.needsToLookupSuggestions()
                // If we are currently in a batch input, we must not resume suggestions, or the result
                // of the batch input will replace the new composition. This may happen in the corner case
                // that the app moves the cursor on its own accord during a batch input.
                || mInputLogicHandler.isInBatchInput()
                // If the cursor is not touching a word, or if there is a selection, return right away.
                || mConnection.hasSelection()
                // If we don't know the cursor location, return.
                || mConnection.getExpectedSelectionStart() < 0) {
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
            return;
        }

        updateInlineEmojiSearch();
        if (isInlineEmojiSearchAction()) {
            mInputLogicHandler.getSuggestedWords(() -> getSuggestedWords(InputStyle.TYPING,
                SuggestedWords.NOT_A_SEQUENCE_NUMBER, this::doShowSuggestionsAndClearAutoCorrectionIndicator));
            return;
        }

        if (!mConnection.isCursorTouchingWord(settingsValues.mSpacingAndPunctuations, true /* checkTextAfter */)) {
            // Show predictions.
            mWordComposer.setCapitalizedModeAtStartComposingTime(CapsMode.OFF);
            mLatinIME.mHandler.postUpdateSuggestionStrip(InputStyle.RECORRECTION);
            // "unselect" the previous text
            mConnection.finishComposingText();
            return;
        }
        TextAtCursor text = mConnection.getTextAtCursor();
        if (null == text) return; // Happens if we don't have an input connection at all
        // If for some strange reason (editor bug or so) we measure the text before the cursor as
        // longer than what the entire text is supposed to be, the safe thing to do is bail out.
        TextAtCursor.WordAtCursor word = text.getWordAtCursor(settingsValues.mSpacingAndPunctuations);
        if (word.getWord().length() <= 0) {
            // Race condition, or touching a word in a non-supported script.
            mLatinIME.setNeutralSuggestionStrip();
            mConnection.finishComposingText();
            return;
        }
        // If there are links, we don't resume suggestions. Making
        // edits to a linkified text through batch commands would ruin the URL spans, and unless
        // we take very complicated steps to preserve the whole link, we can't do things right so
        // we just do not resume because it's safer.
        if (word.getHasUrlSpans()) return;
        restartSuggestions(word);
    }

    private void restartSuggestions(TextAtCursor.WordAtCursor word) {
        int numberOfCharsInWordBeforeCursor = word.getNumberOfCharsBeforeCursor();
        int expectedCursorPosition = mConnection.getExpectedSelectionStart();
        if (numberOfCharsInWordBeforeCursor > expectedCursorPosition) return;
        ArrayList<SuggestedWordInfo> suggestions = new ArrayList<>();
        String typedWordString = word.getWord().toString();
        SuggestedWordInfo typedWordInfo = new SuggestedWordInfo(typedWordString,
                "", SuggestedWords.MAX_SUGGESTIONS + 1,
                SuggestedWordInfo.KIND_TYPED, Dictionary.DICTIONARY_USER_TYPED,
                SuggestedWordInfo.NOT_AN_INDEX,
                SuggestedWordInfo.NOT_A_CONFIDENCE, null);
        suggestions.add(typedWordInfo);
        int i = 0;
        for (SuggestionSpan span : word.getSuggestionSpansAtWord()) {
            for (String s : span.getSuggestions()) { // the spans should be non-null
                ++i;
                if (!TextUtils.equals(s, typedWordString)) {
                    suggestions.add(new SuggestedWordInfo(s,
                            "", SuggestedWords.MAX_SUGGESTIONS - i,
                            SuggestedWordInfo.KIND_RESUMED, Dictionary.DICTIONARY_RESUMED,
                            SuggestedWordInfo.NOT_AN_INDEX,
                            SuggestedWordInfo.NOT_A_CONFIDENCE, null));
                }
            }
        }
        int[] codePoints = StringUtils.toCodePointArray(typedWordString);
        mWordComposer.setComposingWord(codePoints, getCoordinatesForCurrentKeyboard(codePoints));
        mWordComposer.setCursorPositionWithinWord(typedWordString.codePointCount(0, numberOfCharsInWordBeforeCursor));
        mConnection.setComposingRegion(expectedCursorPosition - numberOfCharsInWordBeforeCursor,
                expectedCursorPosition + word.getNumberOfCharsAfterCursor());
        if (suggestions.size() <= 1) {
            // If there weren't any suggestion spans on this word, suggestions#size() will be 1
            // if shouldIncludeResumedWordInSuggestions is true, 0 otherwise. In this case, we
            // have no useful suggestions, so we will try to compute some for it instead.
            mInputLogicHandler.getSuggestedWords(() -> getSuggestedWords(InputStyle.TYPING, word.getText(),
                SuggestedWords.NOT_A_SEQUENCE_NUMBER, this::doShowSuggestionsAndClearAutoCorrectionIndicator));
        } else {
            // We found suggestion spans in the word. We'll create the SuggestedWords out of
            // them, and make willAutoCorrect false. We make typedWordValid false, because the
            // color of the word in the suggestion strip changes according to this parameter,
            // and false gives the correct color.
            final SuggestedWords suggestedWords = new SuggestedWords(suggestions,
                    null /* rawSuggestions */, typedWordInfo, false /* typedWordValid */,
                    false /* willAutoCorrect */, false /* isObsoleteSuggestions */,
                    InputStyle.RECORRECTION, SuggestedWords.NOT_A_SEQUENCE_NUMBER);
            doShowSuggestionsAndClearAutoCorrectionIndicator(suggestedWords);
        }
    }

    private void doShowSuggestionsAndClearAutoCorrectionIndicator(final SuggestedWords suggestedWords) {
        mIsAutoCorrectionIndicatorOn = false;
        setSuggestedWords(suggestedWords);
        if (isInlineEmojiSearchAction()) {
            mLatinIME.mHandler.setSuggestions(suggestedWords);
        } else {
            mLatinIME.mHandler.setSuggestions(SuggestedWords.getEmptyInstance());
        }
    }

    /**
     * Reverts a previous commit with auto-correction.
     * <p>
     * This is triggered upon pressing backspace just after a commit with auto-correction.
     *
     * @param inputTransaction The transaction in progress.
     */
    private void revertCommit(final InputTransaction inputTransaction) {
        final CharSequence originallyTypedWord = mLastComposedWord.mTypedWord;
        final CharSequence committedWord = mLastComposedWord.mCommittedWord;
        final String committedWordString = committedWord.toString();
        final int cancelLength = committedWord.length();
        final String separatorString = mLastComposedWord.mSeparatorString;
        // If our separator is a space, we won't actually commit it,
        // but set the space state to PHANTOM so that a space will be inserted
        // on the next keypress
        final boolean usePhantomSpace = separatorString.equals(Constants.STRING_SPACE);
        // We want java chars, not codepoints for the following.
        final int separatorLength = separatorString.length();
        // TODO: should we check our saved separator against the actual contents of the text view?
        final int deleteLength = cancelLength + separatorLength;
        if (DebugFlags.DEBUG_ENABLED) {
            if (mWordComposer.isComposingWord()) {
                throw new RuntimeException("revertCommit, but we are composing a word");
            }
            final CharSequence wordBeforeCursor =
                    mConnection.getTextBeforeCursor(deleteLength, 0).subSequence(0, cancelLength);
            if (!TextUtils.equals(committedWord, wordBeforeCursor)) {
                throw new RuntimeException("revertCommit check failed: we thought we were "
                        + "reverting \"" + committedWord
                        + "\", but before the cursor we found \"" + wordBeforeCursor + "\"");
            }
        }
        mConnection.deleteTextBeforeCursor(deleteLength);
        if (!TextUtils.isEmpty(committedWord)) {
            unlearnWord(committedWordString, inputTransaction.getSettingsValues(), DictionaryFacilitator.UnlearnEvent.REVERT);
        }
        final String stringToCommit = originallyTypedWord +
                (usePhantomSpace ? "" : separatorString);
        final SpannableString textToCommit = new SpannableString(stringToCommit);
        if (committedWord instanceof SpannableString committedWordWithSuggestionSpans) {
            final Object[] spans = committedWordWithSuggestionSpans.getSpans(0,
                    committedWord.length(), Object.class);
            final int lastCharIndex = textToCommit.length() - 1;
            // We will collect all suggestions in the following array.
            final ArrayList<String> suggestions = new ArrayList<>();
            // First, add the committed word to the list of suggestions.
            suggestions.add(committedWordString);
            for (final Object span : spans) {
                // If this is a suggestion span, we check that the word is not the committed word.
                // That should mostly be the case.
                // Given this, we add it to the list of suggestions, otherwise we discard it.
                if (span instanceof final SuggestionSpan suggestionSpan) {
                    for (final String suggestion : suggestionSpan.getSuggestions()) {
                        if (!suggestion.equals(committedWordString)) {
                            suggestions.add(suggestion);
                        }
                    }
                } else {
                    // If this is not a suggestion span, we just add it as is.
                    textToCommit.setSpan(span, 0, lastCharIndex, committedWordWithSuggestionSpans.getSpanFlags(span));
                }
            }
            // Add the suggestion list to the list of suggestions.
            textToCommit.setSpan(new SuggestionSpan(mLatinIME, inputTransaction.getSettingsValues().mLocale,
                    suggestions.toArray(new String[0]), 0, null),
                    0, lastCharIndex, 0);
        }

        if (inputTransaction.getSettingsValues().mSpacingAndPunctuations.mCurrentLanguageHasSpaces) {
            mConnection.commitText(textToCommit, 1);
            if (usePhantomSpace) {
                mJustRevertedACommit = true;
                mSpaceState = SpaceState.PHANTOM;
            }
        } else {
            // For languages without spaces, we revert the typed string but the cursor is flush
            // with the typed word, so we need to resume suggestions right away.
            final int[] codePoints = StringUtils.toCodePointArray(stringToCommit);
            mWordComposer.setComposingWord(codePoints, getCoordinatesForCurrentKeyboard(codePoints));
            setComposingTextInternal(textToCommit, 1);
        }
        // Don't restart suggestion yet. We'll restart if the user deletes the separator.
        mLastComposedWord = LastComposedWord.NOT_A_COMPOSED_WORD;

        // We have a separator between the word and the cursor: we should show predictions.
        inputTransaction.setRequiresUpdateSuggestions();
    }

    /**
     * @param codePoints code points to get coordinates for.
     * @return x,y coordinates for this keyboard, as a flattened array.
     */
    private int[] getCoordinatesForCurrentKeyboard(int[] codePoints) {
        Keyboard keyboard = KeyboardSwitcher.getInstance().getKeyboard();
        if (null == keyboard) {
            return CoordinateUtils.newCoordinateArray(codePoints.length,
                Constants.NOT_A_COORDINATE, Constants.NOT_A_COORDINATE);
        }
        return keyboard.getCoordinates(codePoints);
    }

    /**
     * Factor in auto-caps and manual caps and compute the current caps mode.
     * @param settingsValues the current settings values.
     * @param keyboardCapsMode the current shift mode of the keyboard. See
     *   KeyboardSwitcher#getKeyboardShiftMode() for possible values.
     * @return the actual caps mode the keyboard is in right now.
     */
    private CapsMode getActualCapsMode(SettingsValues settingsValues, CapsMode keyboardCapsMode) {
        if (keyboardCapsMode != CapsMode.AUTO) {
            return keyboardCapsMode;
        }
        int auto = getCurrentAutoCapsState(settingsValues);
        if (0 != (auto & TextUtils.CAP_MODE_CHARACTERS)) {
            return CapsMode.AUTO_LOCKED;
        }
        if (0 != auto) {
            return CapsMode.AUTO;
        }
        return CapsMode.OFF;
    }

    /**
     * Gets the current auto-caps state, factoring in the space state.
     * <p>
     * This method tries its best to do this in the most efficient possible manner. It avoids
     * getting text from the editor if possible at all.
     * This is called from the KeyboardSwitcher (through a trampoline in LatinIME) because it
     * needs to know auto caps state to display the right layout.
     *
     * @param settingsValues the relevant settings values
     * @return a caps mode from TextUtils.CAP_MODE_* or Constants.TextUtils.CAP_MODE_OFF.
     */
    public int getCurrentAutoCapsState(SettingsValues settingsValues) {
        if (!settingsValues.mAutoCap) return Constants.TextUtils.CAP_MODE_OFF;

        final EditorInfo ei = getCurrentInputEditorInfo();
        if (ei == null) return Constants.TextUtils.CAP_MODE_OFF;
        final int inputType = ei.inputType;
        // Warning: this depends on mSpaceState, which may not be the most current value. If
        // mSpaceState gets updated later, whoever called this may need to be told about it.
        return mConnection.getCursorCapsMode(inputType, settingsValues.mSpacingAndPunctuations,
                SpaceState.PHANTOM == mSpaceState);
    }

    @Nullable
    public RecapitalizeMode getCurrentRecapitalizeState() {
        if (!mRecapitalizeStatus.isStarted()
                || !mRecapitalizeStatus.isSetAt(mConnection.getExpectedSelectionStart(),
                        mConnection.getExpectedSelectionEnd())) {
            // Not recapitalizing at the moment
            return null;
        }
        return mRecapitalizeStatus.getCurrentMode();
    }

    /**
     * @return the editor info for the current editor
     */
    private EditorInfo getCurrentInputEditorInfo() {
        return mLatinIME.getCurrentInputEditorInfo();
    }

    /**
     * Get n-gram context from the nth previous word before the cursor as context
     * for the suggestion process.
     * @param spacingAndPunctuations the current spacing and punctuations settings.
     * @param nthPreviousWord reverse index of the word to get (1-indexed)
     * @return the information of previous words
     */
    public NgramContext getNgramContextFromNthPreviousWordForSuggestion(
            final SpacingAndPunctuations spacingAndPunctuations, final int nthPreviousWord) {
        if (spacingAndPunctuations.mCurrentLanguageHasSpaces) {
            // If we are typing in a language with spaces we can just look up the previous
            // word information from textview.
            return mConnection.getNgramContextFromNthPreviousWord(spacingAndPunctuations, nthPreviousWord);
        }
        if (LastComposedWord.NOT_A_COMPOSED_WORD == mLastComposedWord) {
            return NgramContext.BEGINNING_OF_SENTENCE;
        }
        return new NgramContext(new NgramContext.WordInfo(mLastComposedWord.mCommittedWord.toString()));
    }

    /**
     * @param actionId the action to perform
     */
    private void performEditorAction(final int actionId) {
        mConnection.performEditorAction(actionId);
    }

    /**
     * Perform the processing specific to inputting TLDs.
     * <p>
     * Some keys input a TLD (specifically, the ".com" key) and this warrants some specific
     * processing. First, if this is a TLD, we ignore PHANTOM spaces -- this is done by type
     * of character in onCodeInput, but since this gets inputted as a whole string we need to
     * do it here specifically. Then, if the last character before the cursor is a period, then
     * we cut the dot at the start of ".com". This is because humans tend to type "www.google."
     * and then press the ".com" key and instinctively don't expect to get "www.google..com".
     *
     * @param text the raw text supplied to onTextInput
     * @return the text to actually send to the editor
     */
    private String performSpecificTldProcessingOnTextInput(final String text) {
        if (text.length() <= 1 || text.charAt(0) != Constants.CODE_PERIOD
                || !Character.isLetter(text.charAt(1))) {
            // Not a tld: do nothing.
            return text;
        }
        // We have a TLD (or something that looks like this): make sure we don't add
        // a space even if currently in phantom mode.
        mSpaceState = SpaceState.NONE;
        final int codePointBeforeCursor = mConnection.getCodePointBeforeCursor();
        // If no code point, #getCodePointBeforeCursor returns NOT_A_CODE_POINT.
        if (Constants.CODE_PERIOD == codePointBeforeCursor) {
            return text.substring(1);
        }
        return text;
    }

    /**
     * Resets the whole input state to the starting state.
     * <p>
     * This will clear the composing word, reset the last composed word, clear the suggestion
     * strip and tell the input connection about it so that it can refresh its caches.
     *
     * @param newSelStart the new selection start, in java characters.
     * @param newSelEnd the new selection end, in java characters.
     * @param clearSuggestionStrip whether this method should clear the suggestion strip.
     */
    // TODO: how is this different from startInput ?!
    private void resetEntireInputState(final int newSelStart, final int newSelEnd,
            final boolean clearSuggestionStrip) {
        final boolean shouldFinishComposition = mWordComposer.isComposingWord();
        resetComposingState(true /* alsoResetLastComposedWord */);
        if (clearSuggestionStrip) {
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
        }
        mConnection.resetCachesUponCursorMoveAndReturnSuccess(newSelStart, newSelEnd, shouldFinishComposition);
    }

    /**
     * Resets only the composing state.
     * <p>
     * Compare #resetEntireInputState, which also clears the suggestion strip and resets the
     * input connection caches. This only deals with the composing state.
     *
     * @param alsoResetLastComposedWord whether to also reset the last composed word.
     */
    private void resetComposingState(final boolean alsoResetLastComposedWord) {
        mWordComposer.reset();
        if (alsoResetLastComposedWord) {
            mLastComposedWord = LastComposedWord.NOT_A_COMPOSED_WORD;
        }
    }

    /**
     * Make a {@link helium314.keyboard.latin.suggestions.SuggestedWords} object containing a typed word
     * and obsolete suggestions.
     * See {@link helium314.keyboard.latin.suggestions.SuggestedWords#getTypedWordAndPreviousSuggestions(
     *      SuggestedWordInfo, helium314.keyboard.latin.suggestions.SuggestedWords)}.
     * @param typedWordInfo The typed word as a SuggestedWordInfo.
     * @param previousSuggestedWords The previously suggested words.
     * @return Obsolete suggestions with the newly typed word.
     */
    static SuggestedWords retrieveOlderSuggestions(SuggestedWordInfo typedWordInfo,
            SuggestedWords previousSuggestedWords) {
        SuggestedWords oldSuggestedWords = previousSuggestedWords instanceof PunctuationSuggestions
                ? SuggestedWords.getEmptyInstance() : previousSuggestedWords;
        List<SuggestedWordInfo> typedWordAndPreviousSuggestions =
                SuggestedWords.getTypedWordAndPreviousSuggestions(typedWordInfo, oldSuggestedWords);
        return new SuggestedWords(typedWordAndPreviousSuggestions, null, typedWordInfo, false,
            false, true, oldSuggestedWords.getInputStyle(), SuggestedWords.NOT_A_SEQUENCE_NUMBER);
    }

    /**
     * @return the current {@link Locale} of the {@link #mDictionaryFacilitator} if available. Otherwise
     * {@link Locale#ROOT}.
     */
    @NonNull
    private Locale getDictionaryFacilitatorLocale() {
        return mDictionaryFacilitator != null ? mDictionaryFacilitator.getCurrentLocale() : Locale.ROOT;
    }

    /**
     * Gets a chunk of text with or the auto-correction indicator underline span as appropriate.
     * <p>
     * This method looks at the old state of the auto-correction indicator to put or not put
     * the underline span as appropriate. It is important to note that this does not correspond
     * exactly to whether this word will be auto-corrected to or not: what's important here is
     * to keep the same indication as before.
     * When we add a new code point to a composing word, we don't know yet if we are going to
     * auto-correct it until the suggestions are computed. But in the mean time, we still need
     * to display the character and to extend the previous underline. To avoid any flickering,
     * the underline should keep the same color it used to have, even if that's not ultimately
     * the correct color for this new word. When the suggestions are finished evaluating, we
     * will call this method again to fix the color of the underline.
     *
     * @param text the text on which to maybe apply the span.
     * @return the same text, with the auto-correction underline span if that's appropriate.
     */
    // TODO: Shouldn't this go in some *Utils class instead?
    private CharSequence getTextWithUnderline(final String text) {
        return mIsAutoCorrectionIndicatorOn
                ? SuggestionSpanUtilsKt.getTextWithAutoCorrectionIndicatorUnderline(
                        mLatinIME, text, getDictionaryFacilitatorLocale())
                : text;
    }

    /**
     * Sends a DOWN key event followed by an UP key event to the editor.
     * <p>
     * If possible at all, avoid using this method. It causes all sorts of race conditions with
     * the text view because it goes through a different, asynchronous binder. Also, batch edits
     * are ignored for key events. Use the normal software input methods instead.
     *
     * @param keyCode the key code to send inside the key event.
     */
    public void sendDownUpKeyEvent(final int keyCode) {
        sendDownUpKeyEventWithMetaState(keyCode, 0);
    }

    /**
     * Sends a DOWN key event followed by an UP key event to the editor.
     * <p>
     * If possible at all, avoid using this method. It causes all sorts of race conditions with
     * the text view because it goes through a different, asynchronous binder. Also, batch edits
     * are ignored for key events. Use the normal software input methods instead.
     *
     * @param keyCode the key code to send inside the key event.
     * @param metaState the meta state to send inside the key event, e.g. KeyEvent.META_CTRL_ON
     */
    public void sendDownUpKeyEventWithMetaState(final int keyCode, final int metaState) {
        final long eventTime = SystemClock.uptimeMillis();
        mConnection.sendKeyEvent(new KeyEvent(eventTime, eventTime,
                KeyEvent.ACTION_DOWN, keyCode, 0, metaState, KeyCharacterMap.VIRTUAL_KEYBOARD, 0,
                KeyEvent.FLAG_SOFT_KEYBOARD | KeyEvent.FLAG_KEEP_TOUCH_MODE));
        mConnection.sendKeyEvent(new KeyEvent(SystemClock.uptimeMillis(), eventTime,
                KeyEvent.ACTION_UP, keyCode, 0, metaState, KeyCharacterMap.VIRTUAL_KEYBOARD, 0,
                KeyEvent.FLAG_SOFT_KEYBOARD | KeyEvent.FLAG_KEEP_TOUCH_MODE));
    }

    /**
     * Insert an automatic space, if the options allow it.
     * <p>
     * This checks the options and the text before the cursor are appropriate before inserting
     * an automatic space.
     *
     * @param settingsValues the current values of the settings.
     */
    private void insertAutomaticSpaceIfOptionsAndTextAllow(final SettingsValues settingsValues) {
        if (settingsValues.shouldInsertSpacesAutomatically()
                && settingsValues.mSpacingAndPunctuations.mCurrentLanguageHasSpaces
                && !textBeforeCursorMayBeUrlOrSimilar(settingsValues, true)
                && !mConnection.textBeforeCursorLooksLikeURL() // adding this check to textBeforeCursorMayBeUrlOrSimilar might not be wanted for word continuation (see effect on unit tests)
                && !(mConnection.getCodePointBeforeCursor() == Constants.CODE_PERIOD && mConnection.wordBeforeCursorMayBeEmail())
        ) {
            mConnection.commitCodePoint(Constants.CODE_SPACE);
            // todo: why not remove phantom space state?
        }
    }

    private boolean textBeforeCursorMayBeUrlOrSimilar(final SettingsValues settingsValues, final Boolean forAutoSpace) {
        // URL / mail field and no space -> may be URL
        if (InputTypeUtils.isUriOrEmailType(settingsValues.mInputAttributes.mInputType) &&
                // we never want to commit the first part of the url, but we want to insert autospace if text might be a normal word
                (forAutoSpace ? mConnection.nonWordCodePointAndNoSpaceBeforeCursor(settingsValues.mSpacingAndPunctuations) // avoid detecting URL if it could be a word
                : !mConnection.spaceBeforeCursor()))
            return true;
        // already contains a SometimesWordConnector -> may be URL (not so sure, only do with detection enabled
        if (settingsValues.mUrlDetectionEnabled && settingsValues.mSpacingAndPunctuations.containsSometimesWordConnector(mWordComposer.getTypedWord()))
            return true;
        // "://" before typed word -> very much looks like URL
        final CharSequence textBeforeCursor = mConnection.getTextBeforeCursor(mWordComposer.getTypedWord().length() + 3, 0);
        if (textBeforeCursor != null && textBeforeCursor.toString().startsWith("://"))
            return true;
        return false;
    }

    /**
     * Do the final processing after a batch input has ended. This commits the word to the editor.
     * @param settingsValues the current values of the settings.
     * @param suggestedWords suggestedWords to use.
     */
    public void onUpdateTailBatchInputCompleted(final SettingsValues settingsValues,
            final SuggestedWords suggestedWords, final KeyboardSwitcher keyboardSwitcher) {
        final String batchInputText = suggestedWords.isEmpty() ? null : suggestedWords.getWord(0);
        if (TextUtils.isEmpty(batchInputText)) {
            return;
        }
        mConnection.beginBatchEdit();
        if (SpaceState.PHANTOM == mSpaceState) {
            insertAutomaticSpaceIfOptionsAndTextAllow(settingsValues);
            mSpaceState = SpaceState.NONE;
        }
        mWordComposer.setBatchInputWord(batchInputText);
        enterInlineEmojiSearchIfNeeded(batchInputText.codePointAt(0), settingsValues);
        setComposingTextInternal(batchInputText, 1);
        mConnection.endBatchEdit();
        // Space state must be updated before calling updateShiftState
        if (settingsValues.mAutospaceAfterGestureTyping)
            mSpaceState = SpaceState.PHANTOM;
        keyboardSwitcher.updateShiftState(getCurrentAutoCapsState(settingsValues), getCurrentRecapitalizeState());

        if (isInlineEmojiSearchAction()) {
            searchForEmojiInline(SuggestedWords.NOT_A_SEQUENCE_NUMBER, mLatinIME::setSuggestions);
        }
    }

    /**
     * Commit the typed string to the editor.
     * <p>
     * This is typically called when we should commit the currently composing word without applying
     * auto-correction to it. Typically, we come here upon pressing a separator when the keyboard
     * is configured to not do auto-correction at all (because of the settings or the properties of
     * the editor). In this case, `separatorString' is set to the separator that was pressed.
     * We also come here in a variety of cases with external user action. For example, when the
     * cursor is moved while there is a composition, or when the keyboard is closed, or when the
     * user presses the Send button for an SMS, we don't auto-correct as that would be unexpected.
     * In this case, `separatorString' is set to NOT_A_SEPARATOR.
     *
     * @param settingsValues the current values of the settings.
     * @param separatorString the separator that's causing the commit, or NOT_A_SEPARATOR if none.
     */
    public void commitTyped(SettingsValues settingsValues, String separatorString) {
        if (!mWordComposer.isComposingWord()) return;
        String typedWord = mWordComposer.getTypedWord();
        if (typedWord.length() > 0) {
            boolean isBatchMode = mWordComposer.isBatchMode();
            commitChosenWord(settingsValues, typedWord, null, LastComposedWord.COMMIT_TYPE_USER_TYPED_WORD, separatorString);
            StatsUtils.onWordCommitUserTyped(typedWord, isBatchMode);
        }
    }

    /**
     * Commit the current auto-correction.
     * <p>
     * This will commit the best guess of the keyboard regarding what the user meant by typing
     * the currently composing word. The IME computes suggestions and assigns a confidence score
     * to each of them; when it's confident enough in one suggestion, it replaces the typed string
     * by this suggestion at commit time. When it's not confident enough, or when it has no
     * suggestions, or when the settings or environment does not allow for auto-correction, then
     * this method just commits the typed string.
     * Note that if suggestions are currently being computed in the background, this method will
     * block until the computation returns. This is necessary for consistency (it would be very
     * strange if pressing space would commit a different word depending on how fast you press).
     *
     * @param settingsValues the current value of the settings.
     * @param separator the separator that's causing the commit to happen.
     */
    private void commitCurrentAutoCorrection(SettingsValues settingsValues, String separator, LatinIME.UIHandler handler) {
        // Complete any pending suggestions query first
        if (handler.hasPendingUpdateSuggestions()) {
            handler.cancelUpdateSuggestionStrip();
            // To know the input style here, we should retrieve the in-flight "update suggestions"
            // message and read its arg1 member here. However, the Handler class does not let
            // us retrieve this message, so we can't do that. But in fact, we notice that
            // we only ever come here when the input style was typing. In the case of batch
            // input, we update the suggestions synchronously when the tail batch comes. Likewise
            // for application-specified completions. As for recorrections, we never auto-correct,
            // so we don't come here either. Hence, the input style is necessarily
            // INPUT_STYLE_TYPING.
            performUpdateSuggestionStripSync(settingsValues, InputStyle.TYPING);
        }
        SuggestedWordInfo autoCorrectionOrNull = mWordComposer.getAutoCorrectionOrNull();
        String typedWord = mWordComposer.getTypedWord();
        String stringToCommit = (autoCorrectionOrNull != null) ? autoCorrectionOrNull.getWord() : typedWord;
        boolean isBatchMode = mWordComposer.isBatchMode();
        commitChosenWord(settingsValues, stringToCommit, autoCorrectionOrNull, LastComposedWord.COMMIT_TYPE_DECIDED_WORD, separator);
        if (!typedWord.equals(stringToCommit)) {
            // This will make the correction flash for a short while as a visual clue
            // to the user that auto-correction happened. It has no other effect; in particular
            // note that this won't affect the text inside the text field AT ALL: it only makes
            // the segment of text starting at the supplied index and running for the length
            // of the auto-correction flash. At this moment, the "typedWord" argument is
            // ignored by TextView.
            mConnection.commitCorrection(new CorrectionInfo(mConnection.getExpectedSelectionEnd() - stringToCommit.length(),
                    typedWord, stringToCommit));
            String prevWordsContext = (autoCorrectionOrNull != null)
                    ? autoCorrectionOrNull.getPrevWordsContext()
                    : "";
            StatsUtils.onAutoCorrection(typedWord, stringToCommit, isBatchMode, mDictionaryFacilitator, prevWordsContext);
            StatsUtils.onWordCommitAutoCorrect(stringToCommit, isBatchMode);
        } else {
            StatsUtils.onWordCommitUserTyped(stringToCommit, isBatchMode);
        }
    }

    /**
     * Commits the chosen word to the text field and saves it for later retrieval.
     *
     * @param settingsValues the current values of the settings.
     * @param chosenWord the word we want to commit.
     * @param chosenWordInfo SuggestedWordInfo with the word we want to commit.
     * @param commitType the type of the commit, as one of LastComposedWord.COMMIT_TYPE_*
     * @param separatorString the separator that's causing the commit, or NOT_A_SEPARATOR if none.
     */
    private void commitChosenWord(SettingsValues settingsValues, String chosenWord,
                                  @Nullable SuggestedWordInfo chosenWordInfo, int commitType, String separatorString) {
        long startTimeMillis = 0;
        if (DebugFlags.DEBUG_ENABLED) {
            startTimeMillis = SystemClock.elapsedRealtime();
            Log.d(TAG, "commitChosenWord() : [" + chosenWord + "]");
        }
        // essentially reverted https://github.com/lineageos/android_packages_inputmethods_LatinIME/commit/ee6de1466bc98e27bd414c9a7451f2aee3f9e721
        // can't find any drawback (performance, neither when setting nor when reading)
        final CharSequence chosenWordWithSuggestions = getTextWithSuggestionSpan(mLatinIME, chosenWord,
                mSuggestedWords, getDictionaryFacilitatorLocale());
        if (DebugFlags.DEBUG_ENABLED) {
            long runTimeMillis = SystemClock.elapsedRealtime() - startTimeMillis;
            Log.d(TAG, "commitChosenWord() : " + runTimeMillis + " ms to run "
                    + "SuggestionSpanUtils.getTextWithSuggestionSpan()");
            startTimeMillis = SystemClock.elapsedRealtime();
        }
        // When we are composing word, get n-gram context from the 2nd previous word because the
        // 1st previous word is the word to be committed. Otherwise get n-gram context from the 1st
        // previous word.
        final NgramContext ngramContext = mConnection.getNgramContextFromNthPreviousWord(
                settingsValues.mSpacingAndPunctuations, mWordComposer.isComposingWord() ? 2 : 1);
        if (DebugFlags.DEBUG_ENABLED) {
            long runTimeMillis = SystemClock.elapsedRealtime() - startTimeMillis;
            Log.d(TAG, "commitChosenWord() : " + runTimeMillis + " ms to run "
                    + "Connection.getNgramContextFromNthPreviousWord()");
            Log.d(TAG, "commitChosenWord() : NgramContext = " + ngramContext);
            startTimeMillis = SystemClock.elapsedRealtime();
        }

        if (chosenWordInfo != null && chosenWordInfo.getWordToReplace() != null) {
            // we want to replace more than just the composing span
            mConnection.replaceTextAtCursor(chosenWordInfo.getWordToReplace(), chosenWordWithSuggestions, 1);
        } else
            mConnection.commitText(chosenWordWithSuggestions, 1);

        if (DebugFlags.DEBUG_ENABLED) {
            long runTimeMillis = SystemClock.elapsedRealtime() - startTimeMillis;
            Log.d(TAG, "commitChosenWord() : " + runTimeMillis + " ms to run "
                    + "Connection.commitText");
            startTimeMillis = SystemClock.elapsedRealtime();
        }
        // Add the word to the user history dictionary
        performAdditionToUserHistoryDictionary(settingsValues, chosenWord, ngramContext);
        if (DebugFlags.DEBUG_ENABLED) {
            long runTimeMillis = SystemClock.elapsedRealtime() - startTimeMillis;
            Log.d(TAG, "commitChosenWord() : " + runTimeMillis + " ms to run "
                    + "performAdditionToUserHistoryDictionary()");
            startTimeMillis = SystemClock.elapsedRealtime();
        }
        // TODO: figure out here if this is an auto-correct or if the best word is actually
        // what user typed. Note: currently this is done much later in
        // LastComposedWord#didCommitTypedWord by string equality of the remembered
        // strings.
        mLastComposedWord = mWordComposer.commitWord(commitType, chosenWord, separatorString, ngramContext);
        if (DebugFlags.DEBUG_ENABLED) {
            long runTimeMillis = SystemClock.elapsedRealtime() - startTimeMillis;
            Log.d(TAG, "commitChosenWord() : " + runTimeMillis + " ms to run "
                    + "WordComposer.commitWord()");
        }
    }

    /**
     *  Wraps the selected text into the codepoints. If the same codepoints are
     *  already present before and after the selection, they are removed instead.
     *  (unfortunately Android long-press selection may select one of those codepoints, so unwrap may not work well)
     */
    private void wrapSelection(final int start, final int end) {
        final CharSequence selected = mConnection.getSelectedText(0);
        if (mConnection.getCodePointBeforeCursor() == start) {
            // maybe we want to revert it
            final CharSequence afterCursor = mConnection.getTextAfterCursor(1, 0);
            if (afterCursor.length() > 0 && afterCursor.charAt(0) == end) {
                mConnection.setSelection(mConnection.getExpectedSelectionStart() - 1, mConnection.getExpectedSelectionEnd() + 1);
                mConnection.commitText(selected, 1);
                return;
            }
        }
        mConnection.commitText(StringUtils.newSingleCodePointString(start) + selected + StringUtils.newSingleCodePointString(end), 1);
    }

    /**
     * Retry resetting caches in the rich input connection.
     * <p>
     * When the editor can't be accessed we can't reset the caches, so we schedule a retry.
     * This method handles the retry, and re-schedules a new retry if we still can't access.
     * We only retry up to 5 times before giving up.
     *
     * @param tryResumeSuggestions Whether we should resume suggestions or not.
     * @param remainingTries How many times we may try again before giving up.
     * @return whether true if the caches were successfully reset, false otherwise.
     */
    public boolean retryResetCachesAndReturnSuccess(final boolean tryResumeSuggestions,
            final int remainingTries, final LatinIME.UIHandler handler) {
        final boolean shouldFinishComposition = mConnection.hasSelection()
                || !mConnection.isCursorPositionKnown();
        if (!mConnection.resetCachesUponCursorMoveAndReturnSuccess(
                mConnection.getExpectedSelectionStart(), mConnection.getExpectedSelectionEnd(),
                shouldFinishComposition)) {
            if (0 < remainingTries) {
                handler.postResetCaches(tryResumeSuggestions, remainingTries - 1);
                return false;
            }
            // If remainingTries is 0, we should stop waiting for new tries, however we'll still
            // return true as we need to perform other tasks (for example, loading the keyboard).
        }
        mConnection.tryFixIncorrectCursorPosition();
        if (tryResumeSuggestions) {
            handler.postResumeSuggestions(true /* shouldDelay */);
        }
        return true;
    }

    void getSuggestedWords(InputStyle inputStyle, int sequenceNumber, OnGetSuggestedWordsCallback callback) {
        getSuggestedWords(inputStyle, null, sequenceNumber, callback);
    }

    void getSuggestedWords(InputStyle inputStyle, @Nullable TextAtCursor textAtCursor, int sequenceNumber, OnGetSuggestedWordsCallback callback) {
        Keyboard keyboard = KeyboardSwitcher.getInstance().getKeyboard();
        if (keyboard == null) {
            callback.onGetSuggestedWords(SuggestedWords.getEmptyInstance());
            return;
        }
        if (inputStyle != InputStyle.UPDATE_BATCH && inputStyle != InputStyle.TAIL_BATCH
                        && isInlineEmojiSearchAction()) {
            searchForEmojiInline(sequenceNumber, callback);
            return;
        }
        final SettingsValues settingsValues = Settings.getValues();
        mWordComposer.adviseCapitalizedModeBeforeFetchingSuggestions(
                getActualCapsMode(settingsValues, KeyboardSwitcher.getInstance().getKeyboardCapsMode()));
        try {
            SuggestedWords suggestedWords = mSuggest.getSuggestedWords(
                    mWordComposer.copy(),
                    textAtCursor,
                    getNgramContextFromNthPreviousWordForSuggestion(
                        settingsValues.mSpacingAndPunctuations,
                        // Get the word on which we should search the bigrams. If we are composing
                        // a word, it's whatever is *before* the half-committed word in the buffer,
                        // hence 2; if we aren't, we should just skip whitespace if any, so 1.
                        mWordComposer.isComposingWord() ? 2 : 1),
                    keyboard,
                    settingsValues.mSettingsValuesForSuggestion,
                    true /* autoCorrectEnabled */,
                    inputStyle, sequenceNumber);
            callback.onGetSuggestedWords(suggestedWords);
        } catch (Exception e) {
            // better go without suggestions than have the keyboard crash
            Log.e(TAG, "Error fetching suggested words, using empty words instead", e);
            callback.onGetSuggestedWords(SuggestedWords.getEmptyInstance());
            KeyboardSwitcher.getInstance().showToast("Error getting suggestions", true);
        }
    }

    /**
     * Used as an injection point for each call of
     * {@link RichInputConnection#setComposingText(CharSequence, int)}.
     *
     * <p>Currently using this method is optional and you can still directly call
     * {@link RichInputConnection#setComposingText(CharSequence, int)}, but it is recommended to
     * use this method whenever possible.<p>
     * <p>TODO: Should we move this mechanism to {@link RichInputConnection}?</p>
     *
     * @param newComposingText the composing text to be set
     * @param newCursorPosition the new cursor position
     */
    private void setComposingTextInternal(final CharSequence newComposingText,
            final int newCursorPosition) {
        setComposingTextInternalWithBackgroundColor(newComposingText, newCursorPosition,
                Color.TRANSPARENT, newComposingText.length());
    }

    /**
     * Equivalent to {@link #setComposingTextInternal(CharSequence, int)} except that this method
     * allows to set {@link BackgroundColorSpan} to the composing text with the given color.
     *
     * <p>TODO: Currently the background color is exclusive with the black underline, which is
     * automatically added by the framework. We need to change the framework if we need to have both
     * of them at the same time.</p>
     * <p>TODO: Should we move this method to {@link RichInputConnection}?</p>
     *
     * @param newComposingText the composing text to be set
     * @param newCursorPosition the new cursor position
     * @param backgroundColor the background color to be set to the composing text. Set
     * {@link Color#TRANSPARENT} to disable the background color.
     * @param coloredTextLength the length of text, in Java chars, which should be rendered with
     * the given background color.
     */
    private void setComposingTextInternalWithBackgroundColor(final CharSequence newComposingText,
            final int newCursorPosition, final int backgroundColor, final int coloredTextLength) {
        final CharSequence composingTextToBeSet;
        if (backgroundColor == Color.TRANSPARENT) {
            composingTextToBeSet = newComposingText;
        } else {
            final SpannableString spannable = new SpannableString(newComposingText);
            final BackgroundColorSpan backgroundColorSpan = new BackgroundColorSpan(backgroundColor);
            final int spanLength = Math.min(coloredTextLength, spannable.length());
            spannable.setSpan(backgroundColorSpan, 0, spanLength, Spanned.SPAN_EXCLUSIVE_EXCLUSIVE | Spanned.SPAN_COMPOSING);
            composingTextToBeSet = spannable;
        }
        if (!mConnection.setComposingText(composingTextToBeSet, newCursorPosition))
            // inconsistency in set and found composing text, better cancel composing (should be restarted automatically)
            mWordComposer.reset();
    }

    /**
     * Gets an object allowing private IME commands to be sent to the
     * underlying editor.
     * @return An object for sending private commands to the underlying editor.
     */
    public PrivateCommandPerformer getPrivateCommandPerformer() {
        return mConnection;
    }

    /**
     * Gets the expected index of the first char of the composing span within the editor's text.
     * Returns a negative value in case there appears to be no valid composing span.
     *
     * @see #getComposingLength()
     * @see RichInputConnection#hasSelection()
     * @see RichInputConnection#isCursorPositionKnown()
     * @see RichInputConnection#getExpectedSelectionStart()
     * @see RichInputConnection#getExpectedSelectionEnd()
     * @return The expected index in Java chars of the first char of the composing span.
     */
    // TODO: try and see if we can get rid of this method. Ideally the users of this class should
    // never need to know this.
    public int getComposingStart() {
        if (!mConnection.isCursorPositionKnown() || mConnection.hasSelection()) {
            return -1;
        }
        return mConnection.getExpectedSelectionStart() - mWordComposer.size();
    }

    /**
     * Gets the expected length in Java chars of the composing span.
     * May be 0 if there is no valid composing span.
     * @see #getComposingStart()
     * @return The expected length of the composing span.
     */
    // TODO: try and see if we can get rid of this method. Ideally the users of this class should
    // never need to know this.
    public int getComposingLength() {
        return mWordComposer.size();
    }

    private void paste(String packageName) {
        // some apps ignore KeyEvent.KEYCODE_PASTE, other apps ignore CRTL+V
        // we try to deal with this by committing the text if the clipboard content is simply text,
        // and use KeyEvent.KEYCODE_PASTE otherwise except for apps that are known to ignore it
        String primaryClip = mLatinIME.getClipboardHistoryManager().getPrimaryClipIfText();
        if (primaryClip != null) {
            mConnection.commitText(primaryClip, 1);
            return;
        }
        Log.d(TAG, "pasting non-text content");
        if (AppWorkarounds.INSTANCE.doesntCareAboutKeycodePaste(packageName) || Build.VERSION.SDK_INT < Build.VERSION_CODES.N)
            sendDownUpKeyEventWithMetaState(KeyEvent.KEYCODE_V, KeyEvent.META_CTRL_ON);
        else sendDownUpKeyEvent(KeyEvent.KEYCODE_PASTE);
    }

    private void enterInlineEmojiSearchIfNeeded(int codePoint, SettingsValues settingsValues) {
        if (mEmojiDictionaryFacilitator == null || isInlineEmojiSearchAction()) {
            return;
        }

        if (isStartOfInlineEmojiSearch(codePoint, mConnection.getCodePointBeforeCursor(), mConnection.getCharBeforeBeforeCursor(),
                                       settingsValues)) {
            if (mWordComposer.isBatchMode())
                // when entering inline emoji search with glide typing, the action is not set when the word is added
                // this means we don't detect inline search mode, so we remove to word now
                BackgroundGatheringCache.INSTANCE.removeLast(mWordComposer.getTypedWord());
            setInlineEmojiSearchAction(true);
        }
    }

    private void updateInlineEmojiSearch() {
        setInlineEmojiSearchAction(getInlineEmojiSearchString() != null);
    }

    private void setInlineEmojiSearchAction(boolean on) {
        if (on != isInlineEmojiSearchAction()) {
            KeyboardSwitcher.getInstance().loadKeyboard(mLatinIME.getCurrentInputEditorInfo(), Settings.getValues(),
                            mLatinIME.getCurrentAutoCapsState(), mLatinIME.getCurrentRecapitalizeState(),
                            on? new KeyboardLayoutSet.InternalAction(KeyCode.INLINE_EMOJI_SEARCH_DONE,"!icon/close_history") : null);
        }
    }

    private static boolean isInlineEmojiSearchAction() {
        var keyboard = KeyboardSwitcher.getInstance().getKeyboard();
        var internalAction = keyboard != null ? keyboard.mId.getInternalAction() : null;
        return internalAction != null && internalAction.getCode() == KeyCode.INLINE_EMOJI_SEARCH_DONE;
    }

    private void searchForEmojiInline(int sequenceNumber, OnGetSuggestedWordsCallback callback) {
        var input = getInlineEmojiSearchString();
        if (StringUtils.isEmpty(input)) {
            callback.onGetSuggestedWords(SuggestedWords.getEmptyInstance());
            return;
        }

        var suggestions = mEmojiDictionaryFacilitator.getSuggestions(StringUtilsKt.splitOnWhitespace(input));
        if (suggestions.isEmpty()) {
            callback.onGetSuggestedWords(SuggestedWords.getEmptyInstance());
            return;
        }

        var typedWordInfo = new SuggestedWordInfo(input, "", SuggestedWordInfo.MAX_SCORE, SuggestedWordInfo.KIND_TYPED,
                                 Dictionary.DICTIONARY_USER_TYPED, SuggestedWordInfo.NOT_AN_INDEX, SuggestedWordInfo.NOT_A_CONFIDENCE, null);
        var suggestedWordInfos = new ArrayList<SuggestedWordInfo>(suggestions.size() + 1);
        suggestedWordInfos.add(typedWordInfo);
        for (var suggestion: suggestions) {
            if (suggestion.isEmoji()) {
                Suggest.addDebugInfo(suggestion, input);
                suggestedWordInfos.add(Suggest.useDefaultEmojiSkinTone(suggestion));
            }
        }
        callback.onGetSuggestedWords(new SuggestedWords(suggestedWordInfos, suggestions.getRawSuggestions(), typedWordInfo,
                                     false, false, false, InputStyle.TYPING, sequenceNumber));
    }

    private void deleteTextReplacedByEmoji() {
        mConnection.finishComposingText();
        var inlineEmojiSearchString = getInlineEmojiSearchString();
        if (inlineEmojiSearchString != null) {
            mConnection.deleteTextBeforeCursor(inlineEmojiSearchString.length() + 1);
        } else {
            Log.e("inlineEmojiSearch", "Inconsistent state - inlineEmojiSearchString is null");
        }
    }

    private String getInlineEmojiSearchString() {
        if (mEmojiDictionaryFacilitator == null) {
            return null;
        }

        return getInlineEmojiSearchString(mConnection.getTextBeforeCursor(50, 0));
    }

    /**
     * Gets the inline emoji search string. Rules:
     * - string starts with last colon before the cursor
     * - the character before the colon has to be non-word, non-digit
     * - the character after the colon has to be non-space
     * - the string cannot contain newlines
     * <p>
     * Public for testing.
     */
    public static String getInlineEmojiSearchString(CharSequence textBeforeCursor) {
        if (textBeforeCursor == null) {
            return null;
        }

        var text = textBeforeCursor.toString();
        var markerIndex = text.lastIndexOf(INLINE_EMOJI_SEARCH_MARKER);
        if (markerIndex < 0 || text.length() < markerIndex + 2) {
            return null;
        }

        if (markerIndex > 0 && ! isValidInlineEmojiSearchPreviousChar(text.codePointAt(markerIndex - 1), Settings.getValues())) {
            return null;
        }

        if (Character.isWhitespace(text.codePointAt(markerIndex + 1))) {
            return null;
        }

        if (text.indexOf('\n', markerIndex + 2) >= 0) {
            return null;
        }

        return text.substring(markerIndex + 1);
    }

    // public for testing
    public static boolean isStartOfInlineEmojiSearch(int codePoint, int codePointBeforeCursor, int charBeforeBeforeCursor,
                                                      SettingsValues settingsValues) {
        return codePointBeforeCursor == INLINE_EMOJI_SEARCH_MARKER && codePoint != INLINE_EMOJI_SEARCH_MARKER
                && ! Character.isWhitespace(codePoint) && isValidInlineEmojiSearchPreviousChar(charBeforeBeforeCursor, settingsValues);
    }

    private static boolean isValidInlineEmojiSearchPreviousChar(int charBeforeBeforeCursor, SettingsValues settingsValues) {
        return ! Character.isDigit(charBeforeBeforeCursor) && ! settingsValues.isWordCodePoint(charBeforeBeforeCursor);
    }

    public void updateEmojiDictionary(Locale locale) {
        if (Settings.getValues().mInlineEmojiSearch && Settings.getValues().needsToLookupSuggestions() && ! mLatinIME.isEmojiSearch()) {
            if (mEmojiDictionaryFacilitator == null || ! mEmojiDictionaryFacilitator.isForLocale(locale)) {
                closeEmojiDictionary();
                mEmojiDictionaryFacilitator = EmojiSearchActivity.createEmojiDictFacilitatorForCurrentSettings(mLatinIME);
            }
        } else {
            closeEmojiDictionary();
        }
    }

    private void closeEmojiDictionary() {
        if (mEmojiDictionaryFacilitator != null) {
            mEmojiDictionaryFacilitator.closeDictionaries();
            mEmojiDictionaryFacilitator = null;
        }
    }

    private static boolean isSpellingChallengeTrigger(final int codePoint) {
        return codePoint == Constants.CODE_SPACE
                || codePoint == '.'
                || codePoint == ','
                || codePoint == '!'
                || codePoint == '?'
                || codePoint == ';'
                || codePoint == ':';
    }

    private void clearSpellingChallenge() {
        mIsSpellingLocked = false;
        mSpellingTargetWord = null;
        mSpellingTypedWord = null;
        mSpellingWordStart = -1;
        mSpellingWordEnd = -1;
    }

    private void clearEditingMisspelledWord() {
        mIsEditingMisspelledWord = false;
        mEditingWordText = null;
        mEditingWordStart = -1;
        mEditingWordEnd = -1;
    }

    private void updateEditingMisspelledWordFromCursor(SettingsValues settingsValues) {
        TextAtCursor text = mConnection.getTextAtCursor();
        if (text == null) return;
        TextAtCursor.WordAtCursor word = text.getWordAtCursor(settingsValues.mSpacingAndPunctuations);
        if (word.getWord().length() > 0) {
            mEditingWordText = word.getWord().toString();
            int cursor = mConnection.getExpectedSelectionStart();
            if (cursor != Constants.NOT_A_CURSOR_POSITION) {
                mEditingWordStart = cursor - word.getNumberOfCharsBeforeCursor();
                mEditingWordEnd = cursor + word.getNumberOfCharsAfterCursor();
            }
        } else {
            clearEditingMisspelledWord();
        }
    }

    private boolean checkEditedWordAndMaybeRelock(String editedWord, int wordStart, int wordEnd,
            SettingsValues settingsValues) {
        AsyncResultHolder<SuggestedWords> holder = new AsyncResultHolder<>("SpellingCheck");
        mInputLogicHandler.getSuggestedWords(() -> {
            Keyboard keyboard = KeyboardSwitcher.getInstance().getKeyboard();
            if (keyboard == null) {
                holder.set(SuggestedWords.getEmptyInstance());
                return;
            }
            WordComposer tempComposer = new WordComposer();
            int[] codePoints = StringUtils.toCodePointArray(editedWord);
            tempComposer.setComposingWord(codePoints, getCoordinatesForCurrentKeyboard(codePoints));
            try {
                SuggestedWords sw = mSuggest.getSuggestedWords(
                        tempComposer,
                        null,
                        NgramContext.BEGINNING_OF_SENTENCE,
                        keyboard,
                        settingsValues.mSettingsValuesForSuggestion,
                        true /* autoCorrectEnabled */,
                        InputStyle.TYPING,
                        SuggestedWords.NOT_A_SEQUENCE_NUMBER);
                holder.set(sw);
            } catch (Exception e) {
                holder.set(SuggestedWords.getEmptyInstance());
            }
        });
        SuggestedWords suggestedWords = holder.get(null, Constants.GET_SUGGESTED_WORDS_TIMEOUT);
        String correction = findSpellingCorrection(editedWord, suggestedWords);
        if (correction != null) {
            mSuggestedWords = suggestedWords;
            if (startSpellingChallengeAtRange(editedWord, correction, wordStart, wordEnd, settingsValues)) {
                return true;
            }
        }
        return false;
    }

    @Nullable
    private SuggestedWords getSuggestedWordsDirectlyForSpelling(final String typedWord, final SettingsValues settingsValues) {
        Keyboard keyboard = KeyboardSwitcher.getInstance().getKeyboard();
        if (keyboard == null || TextUtils.isEmpty(typedWord)) {
            return null;
        }
        try {
            return mSuggest.getSuggestedWords(
                    mWordComposer.copy(),
                    null,
                    getNgramContextFromNthPreviousWordForSuggestion(
                            settingsValues.mSpacingAndPunctuations, 2),
                    keyboard,
                    settingsValues.mSettingsValuesForSuggestion,
                    true /* autoCorrectEnabled */,
                    InputStyle.TYPING,
                    SuggestedWords.NOT_A_SEQUENCE_NUMBER);
        } catch (Exception e) {
            return null;
        }
    }

    private static final Map<String, Integer> COMMON_ENGLISH_WEIGHTS = new HashMap<>();
    static {
        final String[] tier1 = {
            "about", "after", "again", "against", "almost", "along", "already", "also", "although", "always",
            "among", "another", "answer", "around", "asked", "away", "back", "because", "become", "been",
            "before", "began", "begin", "behind", "being", "below", "between", "both", "bring", "brought",
            "build", "built", "called", "came", "cannot", "carry", "cause", "center", "certain", "change",
            "check", "child", "children", "city", "class", "clear", "close", "come", "comes", "coming",
            "common", "company", "complete", "control", "could", "country", "course", "cover", "create", "daily",
            "days", "decide", "does", "doing", "done", "door", "down", "during", "each", "early",
            "earth", "easy", "either", "else", "enough", "even", "ever", "every", "everyone", "everything",
            "example", "eyes", "face", "fact", "family", "father", "feel", "feeling", "feet", "felt",
            "find", "first", "five", "follow", "food", "form", "found", "four", "friend", "friends",
            "from", "front", "full", "game", "gave", "general", "getting", "girl", "give", "given",
            "going", "good", "government", "great", "group", "grow", "hand", "hands", "happen", "happy",
            "hard", "have", "having", "head", "health", "hear", "heard", "heart", "help", "here",
            "high", "himself", "history", "hold", "home", "hope", "hour", "hours", "house", "however",
            "human", "hundred", "idea", "ideas", "important", "include", "inside", "instead", "into", "issue",
            "itself", "just", "keep", "kept", "kind", "knew", "know", "known", "land", "large",
            "last", "late", "later", "learn", "least", "leave", "left", "less", "letter", "level",
            "life", "light", "like", "likely", "line", "list", "listen", "little", "live", "living",
            "local", "long", "look", "looking", "love", "made", "main", "make", "making", "many",
            "market", "matter", "maybe", "mean", "means", "meet", "member", "might", "mind", "minute",
            "minutes", "miss", "moment", "money", "month", "months", "more", "morning", "most", "mother",
            "move", "much", "music", "must", "myself", "name", "nation", "national", "near", "need",
            "needs", "never", "news", "next", "night", "nothing", "notice", "number", "often", "once",
            "only", "open", "order", "other", "others", "outside", "over", "paper", "parent", "part",
            "parts", "party", "pass", "past", "people", "perhaps", "person", "phone", "photo", "place",
            "plan", "play", "please", "point", "policy", "possible", "power", "present", "pretty", "price",
            "probably", "problem", "problems", "process", "product", "program", "project", "provide", "public", "question",
            "quick", "quickly", "quite", "rather", "reach", "read", "reading", "ready", "real", "really",
            "reason", "receive", "recent", "record", "remember", "report", "result", "return", "right", "room",
            "round", "rule", "running", "said", "same", "school", "second", "seem", "seems", "seen",
            "self", "send", "sense", "sent", "series", "service", "several", "shall", "share", "short",
            "should", "show", "shown", "side", "simple", "since", "single", "sister", "small", "social",
            "some", "someone", "something", "sometimes", "soon", "sorry", "sound", "space", "speak", "special",
            "spend", "spent", "stand", "start", "state", "stay", "step", "still", "stop", "store",
            "story", "street", "strong", "student", "study", "stuff", "style", "such", "support", "sure",
            "system", "table", "take", "taken", "taking", "talk", "talking", "team", "tell", "telling",
            "term", "test", "than", "thank", "thanks", "that", "their", "them", "themselves", "then",
            "there", "these", "they", "thing", "things", "think", "thinking", "third", "this", "those",
            "though", "thought", "thousand", "three", "through", "time", "times", "today", "together", "told",
            "tomorrow", "tonight", "took", "total", "touch", "toward", "town", "track", "trade", "train",
            "travel", "treat", "tree", "tried", "trip", "trouble", "true", "trust", "truth", "trying",
            "turn", "turned", "twelve", "twenty", "twice", "type", "under", "understand", "unit", "until",
            "upon", "used", "using", "usual", "usually", "value", "very", "video", "view", "visit",
            "voice", "wait", "waiting", "walk", "walking", "want", "wanted", "wants", "warm", "watch",
            "water", "ways", "week", "weeks", "weight", "welcome", "well", "went", "were", "west",
            "what", "whatever", "when", "where", "whether", "which", "while", "white", "whole", "whom",
            "whose", "wide", "wife", "will", "wind", "window", "wish", "with", "within", "without",
            "woman", "women", "wonder", "word", "words", "work", "worked", "working", "works", "world",
            "worry", "worse", "worst", "worth", "would", "write", "writing", "written", "wrong", "wrote",
            "year", "years", "yellow", "yesterday", "young", "your", "yourself"
        };
        for (String w : tier1) {
            COMMON_ENGLISH_WEIGHTS.put(w, 45);
        }
        final String[] tier2 = {
            "accept", "access", "accident", "account", "achieve", "achieved", "across", "action", "active", "actual",
            "actually", "address", "admit", "advice", "advise", "affect", "afford", "afraid", "agency", "agree",
            "ahead", "allow", "amateur", "amazing", "amount", "analysis", "ancient", "animal", "announce", "annual",
            "anybody", "anymore", "anyone", "anything", "anyway", "anywhere", "apart", "apartment", "apparent", "appear",
            "apple", "apply", "approach", "appropriate", "approve", "area", "argue", "argument", "arrange", "arrive",
            "article", "artist", "asleep", "aspect", "assume", "attach", "attack", "attempt", "attend", "attention",
            "attitude", "attract", "audience", "author", "available", "average", "avoid", "awake", "award", "aware",
            "awful", "balance", "basic", "basically", "basis", "battery", "beach", "beautiful", "beauty", "bedroom",
            "behavior", "belief", "believe", "believed", "belong", "benefit", "beside", "besides", "better", "beyond",
            "billion", "birthday", "blank", "blood", "board", "border", "borrow", "bother", "bottle", "bottom",
            "branch", "brave", "bread", "break", "breakfast", "breath", "breathe", "bridge", "brief", "bright",
            "brilliant", "broad", "broken", "brother", "brown", "budget", "building", "bunch", "burden", "business",
            "butter", "button", "buyer", "cabinet", "calendar", "camera", "campaign", "campus", "cancel", "cancer",
            "candidate", "capable", "capacity", "capital", "captain", "capture", "carbon", "career", "careful", "carefully",
            "carpet", "category", "ceiling", "celebrate", "central", "century", "ceremony", "certainly", "chain", "chair",
            "challenge", "chamber", "champion", "chance", "channel", "chapter", "character", "charge", "charity", "chart",
            "cheap", "cheese", "chemical", "chest", "chicken", "chief", "choice", "choose", "chosen", "church",
            "circle", "citizen", "civil", "claim", "classic", "clean", "clearly", "client", "climate", "climb",
            "clinical", "clock", "closely", "closer", "clothes", "clothing", "cloud", "coach", "coast", "coffee",
            "collect", "collection", "college", "color", "colour", "column", "combine", "comfort", "comfortable", "command",
            "comment", "commercial", "commission", "commit", "committee", "communicate", "community", "compare", "compete", "competition",
            "complain", "complaint", "completely", "complex", "component", "computer", "concentrate", "concept", "concern", "concert",
            "conclude", "conclusion", "condition", "conduct", "conference", "confidence", "confident", "confirm", "conflict", "confuse",
            "confused", "connect", "connection", "conscious", "consider", "consist", "consistent", "constant", "construct", "consumer",
            "contact", "contain", "content", "contest", "context", "continue", "contract", "contrast", "contribute", "conversation",
            "convert", "convince", "cookie", "cooking", "corner", "corporate", "correct", "correctly", "council", "count",
            "counter", "county", "couple", "courage", "court", "cousin", "coverage", "craft", "crash", "crazy",
            "cream", "creative", "creature", "credit", "crime", "criminal", "crisis", "criteria", "critic", "critical",
            "criticism", "crowd", "crucial", "culture", "curious", "current", "currently", "curtain", "custom", "customer",
            "cycle", "damage", "dance", "danger", "dangerous", "darkness", "database", "daughter", "dealer", "debate",
            "decade", "decent", "decision", "declare", "decline", "decorate", "decrease", "deeply", "defeat", "defend",
            "defense", "define", "definite", "definitely", "definition", "degree", "delay", "delete", "delicate", "deliver",
            "delivery", "demand", "democracy", "demonstrate", "density", "depart", "department", "depend", "dependent", "deposit",
            "depressed", "depth", "deputy", "derive", "describe", "description", "desert", "deserve", "design", "designer",
            "desire", "desperate", "despite", "dessert", "destroy", "detail", "detailed", "detect", "determine", "develop",
            "development", "device", "devote", "dialogue", "diamond", "diary", "dictionary", "differ", "difference", "different",
            "differently", "difficult", "difficulty", "digital", "dimension", "dinner", "direct", "direction", "directly", "director",
            "dirty", "disappear", "disaster", "discipline", "discount", "discover", "discovery", "discuss", "discussion", "disease",
            "display", "dispute", "distance", "distant", "distinct", "distribute", "district", "disturb", "diverse", "divide",
            "division", "divorce", "doctor", "document", "dollar", "domestic", "dominant", "dominate", "donate", "double",
            "doubt", "download", "downtown", "dozen", "draft", "drama", "dramatic", "drawer", "drawing", "dream",
            "dress", "drink", "drive", "driver", "driving", "drunk", "eager", "earlier", "easily", "eastern",
            "eating", "economic", "economy", "edition", "editor", "educate", "education", "effect", "effective", "effectively",
            "efficient", "effort", "eight", "either", "elderly", "elect", "election", "electric", "electronic", "element",
            "elevator", "eliminate", "elsewhere", "email", "embarrass", "embarrassed", "emerge", "emergency", "emotion", "emotional",
            "emphasis", "emphasize", "empire", "employ", "employee", "employer", "employment", "empty", "enable", "encounter",
            "encourage", "ending", "enemy", "energy", "engage", "engine", "engineer", "enhance", "enjoy", "enormous",
            "ensure", "enter", "enterprise", "entertain", "entire", "entirely", "entrance", "entry", "envelope", "environment",
            "episode", "equal", "equally", "equipment", "equivalent", "error", "escape", "especially", "essay", "essential",
            "establish", "estate", "estimate", "ethnic", "evaluate", "evening", "event", "eventually", "everybody", "everyday",
            "everywhere", "evidence", "exact", "exactly", "examine", "exceed", "excellent", "except", "exception", "exchange",
            "excited", "exciting", "exclude", "excuse", "execute", "executive", "exercise", "exhibit", "exist", "existence",
            "existing", "expand", "expect", "expense", "expensive", "experience", "experiment", "expert", "explain", "explanation",
            "explode", "explore", "export", "expose", "express", "expression", "extend", "extension", "extensive", "extent",
            "external", "extra", "extraordinary", "extreme", "extremely", "fabric", "facility", "factor", "factory", "faculty",
            "failure", "fairly", "faith", "false", "familiar", "famous", "fancy", "fantastic", "farmer", "fashion",
            "faster", "fatal", "fault", "favor", "favorite", "favourite", "feature", "federal", "feedback", "fellow",
            "female", "fence", "festival", "fever", "fewer", "fiber", "fiction", "field", "fifteen", "fifth",
            "fifty", "fight", "fighter", "fighting", "figure", "final", "finally", "finance", "financial", "finding",
            "finger", "finish", "finished", "fishing", "fitness", "fixed", "flame", "flash", "flavor", "flight",
            "float", "flood", "floor", "flour", "flower", "focus", "folder", "following", "football", "force",
            "foreign", "forest", "forever", "forget", "forgive", "formal", "format", "former", "formula", "forth",
            "fortune", "forty", "forum", "forward", "foundation", "founder", "fourth", "frame", "framework", "frankly",
            "freedom", "freeze", "frequent", "frequently", "fresh", "friendly", "friendship", "frighten", "fruit", "frustrate",
            "fully", "function", "fundamental", "funeral", "funny", "furniture", "further", "future", "galaxy", "gallery",
            "garage", "garbage", "garden", "garlic", "gather", "gender", "generate", "generation", "generous", "genetic",
            "genius", "gentle", "gentleman", "genuine", "gesture", "ghost", "giant", "glance", "glass", "global",
            "glove", "golden", "governor", "grab", "grace", "grade", "gradually", "graduate", "grain", "grammar",
            "grand", "grandfather", "grandmother", "grant", "grape", "graph", "grasp", "grass", "grateful", "grave",
            "gravity", "greatly", "green", "greet", "grocery", "ground", "growth", "guarantee", "guard", "guess",
            "guest", "guide", "guideline", "guilty", "guitar", "habit", "hammer", "handle", "handsome", "happened",
            "happily", "happiness", "harbor", "hardly", "hardware", "harvest", "headline", "healthy", "hearing", "heaven",
            "heavily", "heavy", "height", "helicopter", "hello", "helmet", "helpful", "hence", "heritage", "hesitate",
            "hidden", "highlight", "highly", "highway", "himself", "historic", "historical", "hobby", "hockey", "holiday",
            "honest", "honestly", "honey", "honor", "honour", "horizon", "horror", "horse", "hospital", "hostile",
            "hotel", "household", "housing", "humble", "humor", "humour", "hungry", "hunter", "hunting", "hurry",
            "husband", "hypothesis", "ideal", "identify", "identity", "ignore", "illegal", "illness", "illustrate", "image",
            "imagination", "imagine", "immediate", "immediately", "immigrant", "impact", "implement", "imply", "import", "importance",
            "impose", "impossible", "impress", "impression", "impressive", "improve", "improvement", "incident", "including", "income",
            "increase", "increased", "increasing", "incredible", "indeed", "independent", "index", "indicate", "individual", "industrial",
            "industry", "infant", "infection", "inflation", "influence", "inform", "information", "ingredient", "initial", "initially",
            "initiative", "injure", "injury", "inner", "innocent", "innovation", "input", "inquiry", "insect", "insert",
            "insight", "insist", "inspect", "inspire", "install", "instance", "instant", "instantly", "instinct", "institute",
            "institution", "instruct", "instruction", "instrument", "insurance", "intellectual", "intelligence", "intelligent", "intend", "intense",
            "intensity", "intention", "interact", "interest", "interested", "interesting", "internal", "international", "internet", "interpret",
            "interrupt", "interval", "interview", "intimate", "introduce", "introduction", "invade", "invent", "invention", "invest",
            "investigate", "investment", "investor", "invisible", "invitation", "invite", "involve", "involved", "involvement", "island",
            "isolate", "jacket", "jealous", "jewelry", "jewellery", "joint", "journal", "journalist", "journey", "judge",
            "judgment", "juice", "junior", "justice", "justify", "keeper", "kettle", "keyboard", "kitchen", "knife",
            "knock", "knowledge", "label", "labor", "laboratory", "labour", "ladder", "landscape", "language", "laptop",
            "largely", "laser", "lately", "latest", "latter", "laugh", "laughter", "launch", "laundry", "lawyer",
            "layer", "leader", "leadership", "leading", "league", "leather", "lecture", "legal", "legend", "legislation",
            "legitimate", "leisure", "lemon", "length", "lesson", "liberal", "liberty", "library", "license", "licence",
            "lifestyle", "lifetime", "limit", "limitation", "limited", "linear", "liquid", "literary", "literature", "living",
            "loaded", "lobby", "locate", "location", "logical", "lonely", "loose", "losing", "lounge", "lovely",
            "lover", "lower", "loyal", "lucky", "luggage", "lunch", "luxury", "machine", "madam", "magazine",
            "magic", "magnet", "maiden", "mainly", "maintain", "maintenance", "major", "majority", "maker", "makeup",
            "manage", "management", "manager", "manner", "manual", "manufacture", "margin", "marine", "marker", "marriage",
            "married", "marry", "massive", "master", "match", "material", "mathematics", "mature", "maximum", "mayor",
            "meaning", "meanwhile", "measure", "measurement", "mechanic", "mechanism", "media", "medical", "medicine", "medium",
            "meeting", "melody", "membership", "memory", "mental", "mention", "mentor", "merchant", "mercy", "merely",
            "merge", "merit", "message", "metal", "meter", "method", "metre", "middle", "midnight", "military",
            "million", "mineral", "minimal", "minimum", "minister", "ministry", "minor", "minority", "miracle", "mirror",
            "misery", "missile", "missing", "mission", "mistake", "mixed", "mixture", "mobile", "model", "moderate",
            "modern", "modest", "modify", "module", "moisture", "molecule", "monitor", "monkey", "monster", "monthly",
            "monument", "moral", "moreover", "mortgage", "mostly", "motion", "motivate", "motivation", "motor", "mount",
            "mountain", "mouse", "mouth", "movement", "movie", "multiple", "murder", "muscle", "museum", "mushroom",
            "musical", "musician", "mutual", "mystery", "naked", "namely", "narrow", "native", "natural", "naturally",
            "nature", "naval", "navigate", "nearby", "nearly", "neatly", "necessarily", "necessary", "needle", "negative",
            "neglect", "negotiate", "neighbor", "neighborhood", "neighbour", "neighbourhood", "neither", "nephew", "nerve", "nervous",
            "network", "neutral", "nevertheless", "newly", "newspaper", "nickel", "niece", "nightmare", "nineteen", "ninety",
            "ninth", "noble", "nobody", "noise", "noisy", "nominal", "nominee", "nonetheless", "normal", "normally",
            "north", "northern", "notebook", "nothing", "notion", "novel", "nowhere", "nuclear", "numerous", "nurse",
            "nursery", "nutrition", "object", "objective", "obligation", "observe", "observer", "obtain", "obvious", "obviously",
            "occasion", "occasional", "occasionally", "occupation", "occupy", "occur", "occurred", "occurrence", "ocean", "october",
            "offend", "offense", "offensive", "offer", "office", "officer", "official", "offset", "online", "opening",
            "opera", "operate", "operation", "operator", "opinion", "opponent", "opportunity", "oppose", "opposite", "opposition",
            "optical", "optimistic", "option", "orange", "orbit", "orchestra", "ordinary", "organ", "organic", "organization",
            "organize", "orient", "origin", "original", "originally", "orphan", "otherwise", "ought", "outcome", "outdoor",
            "outer", "outfit", "outlet", "outline", "output", "outrage", "outside", "outstanding", "overall", "overcome",
            "overlook", "overnight", "overseas", "overwhelm", "owner", "ownership", "oxygen", "package", "packet", "paddle",
            "painful", "paint", "painter", "painting", "palace", "panel", "panic", "parade", "paragraph", "parallel",
            "parameter", "parcel", "pardon", "parking", "parliament", "partial", "partially", "participate", "particle", "particular",
            "particularly", "partly", "partner", "partnership", "passage", "passenger", "passion", "passive", "passport", "password",
            "pasta", "paste", "patch", "patent", "patience", "patient", "patrol", "patron", "pattern", "pause",
            "payment", "peace", "peaceful", "peanut", "peasant", "peculiar", "pedal", "penalty", "pencil", "pending",
            "penetrate", "penguin", "penny", "pension", "pepper", "perceive", "percent", "percentage", "perception", "perfect",
            "perfectly", "perform", "performance", "performer", "perfume", "period", "permanent", "permission", "permit", "persist",
            "personal", "personality", "personally", "personnel", "perspective", "persuade", "petition", "petrol", "pharmacy", "phase",
            "phenomenon", "philosophy", "photograph", "photographer", "phrase", "physical", "physically", "physician", "physics", "piano",
            "pickup", "picnic", "picture", "piece", "pigeon", "pillow", "pilot", "pinch", "pioneer", "pirate",
            "pistol", "pitch", "pizza", "plain", "planet", "planning", "plant", "plastic", "plate", "platform",
            "player", "pleasant", "pleasure", "pledge", "plenty", "pocket", "poetry", "poison", "polar", "police",
            "polish", "polite", "political", "politician", "politics", "pollution", "popular", "population", "porch", "portable",
            "portion", "portrait", "position", "positive", "possess", "possession", "possibility", "possibly", "postage", "postal",
            "poster", "postpone", "potato", "potential", "potentially", "pottery", "poultry", "pound", "powder", "powerful",
            "practical", "practice", "practise", "praise", "prayer", "preach", "precaution", "precede", "precious", "precise",
            "precisely", "precision", "predict", "prediction", "prefer", "preference", "pregnant", "prejudice", "preliminary", "premier",
            "premise", "premium", "preparation", "prepare", "prescribe", "presence", "presentation", "preserve", "president", "presidential",
            "press", "pressure", "presumably", "presume", "pretend", "prevail", "prevent", "preview", "previous", "previously",
            "pride", "priest", "primarily", "primary", "prime", "primitive", "prince", "princess", "principal", "principle",
            "print", "printer", "prior", "priority", "prison", "prisoner", "privacy", "private", "privilege", "prize",
            "probability", "probable", "procedure", "proceed", "processing", "processor", "proclaim", "produce", "producer", "production",
            "productive", "profession", "professional", "professor", "profile", "profit", "profitable", "profound", "programmer", "progress",
            "progressive", "prohibit", "projection", "prominent", "promise", "promote", "promotion", "prompt", "pronounce", "proof",
            "proper", "properly", "property", "proportion", "proposal", "propose", "prospect", "prosperity", "protect", "protection",
            "protective", "protein", "protest", "protocol", "proud", "prove", "provider", "province", "provision", "provoke",
            "psychological", "psychology", "publication", "publicity", "publicly", "publish", "publisher", "pudding", "pulse", "pumpkin",
            "punch", "punish", "punishment", "pupil", "puppet", "purchase", "purely", "purple", "purpose", "purse",
            "pursue", "pursuit", "puzzle", "pyramid", "qualify", "quality", "quantity", "quarter", "quartz", "queen",
            "query", "quest", "questionnaire", "queue", "quiet", "quietly", "quilt", "quota", "quote", "rabbit",
            "racial", "racing", "radar", "radiation", "radical", "radio", "radius", "railway", "rainbow", "raise",
            "rally", "ranch", "random", "range", "rapid", "rapidly", "rarely", "ratio", "rational", "rattle",
            "razor", "react", "reaction", "reader", "readily", "reality", "realize", "realise", "realm", "reasonable",
            "rebel", "rebuild", "recall", "receipt", "received", "receiver", "receiving", "recently", "reception", "recipe",
            "recipient", "reckon", "recognition", "recognize", "recognise", "recommend", "recommendation", "reconcile", "recording", "recover",
            "recovery", "recreation", "recruit", "rectangle", "recycle", "reduce", "reduction", "refer", "referee", "reference",
            "refine", "reflect", "reflection", "reform", "refresh", "refrigerator", "refuge", "refugee", "refund", "refusal",
            "refuse", "regard", "regarding", "regardless", "regime", "region", "regional", "register", "registration", "regret",
            "regular", "regularly", "regulate", "regulation", "rehearsal", "reign", "reinforce", "reject", "relate", "related",
            "relation", "relationship", "relative", "relatively", "relax", "release", "relevant", "reliable", "relief", "relieve",
            "religion", "religious", "reluctant", "rely", "remain", "remainder", "remaining", "remains", "remark", "remarkable",
            "remedy", "remind", "reminder", "remote", "removal", "remove", "render", "renew", "rental", "repair",
            "repeat", "repeatedly", "replace", "replacement", "reply", "reporter", "represent", "representation", "representative", "reproduce",
            "republic", "republican", "reputation", "request", "require", "requirement", "rescue", "research", "researcher", "resemble",
            "resent", "reservation", "reserve", "reservoir", "reside", "residence", "resident", "residential", "resign", "resist",
            "resistance", "resolution", "resolve", "resort", "resource", "respect", "respective", "respectively", "respond", "response",
            "responsibility", "responsible", "restaurant", "restore", "restrain", "restrict", "restriction", "resume", "retail", "retain",
            "retire", "retirement", "retreat", "retrieve", "reveal", "revenge", "revenue", "reverse", "review", "revise",
            "revision", "revive", "revolution", "revolutionary", "reward", "rhythm", "ribbon", "ridiculous", "rifle", "rightly",
            "rigid", "rigorous", "rinse", "ripen", "ritual", "rival", "river", "roast", "robber", "robbery",
            "robot", "robust", "rocket", "roller", "romance", "romantic", "rooster", "rotate", "rotation", "rotten",
            "rough", "roughly", "route", "routine", "royal", "rubber", "rubbish", "rugby", "ruler", "rumor",
            "rumour", "runner", "rural", "sacred", "sacrifice", "saddle", "sadly", "sadness", "safely", "safety",
            "sailing", "sailor", "saint", "salad", "salary", "salmon", "salon", "salute", "sample", "sanction",
            "sandal", "sandwich", "satellite", "satisfaction", "satisfactory", "satisfy", "saturday", "sauce", "saucer", "sausage",
            "savage", "saving", "savings", "scale", "scandal", "scarce", "scare", "scared", "scarf", "scatter",
            "scenario", "scene", "scenery", "scent", "schedule", "scheme", "scholar", "scholarship", "science", "scientific",
            "scientist", "scissors", "scold", "scoop", "scope", "score", "scout", "scramble", "scrap", "scrape",
            "scratch", "scream", "screen", "screw", "script", "scroll", "scrub", "sculpture", "seafood", "search",
            "season", "seasonal", "secondly", "secret", "secretary", "section", "sector", "secure", "security", "segment",
            "seize", "seldom", "select", "selection", "selfish", "seller", "semester", "seminar", "senate", "senator",
            "senior", "sensation", "sensible", "sensitive", "sentence", "sentiment", "separate", "separated", "separately", "separation",
            "september", "sequence", "sergeant", "serious", "seriously", "sermon", "servant", "serve", "server", "session",
            "setting", "settle", "settlement", "settler", "seven", "seventeen", "seventh", "seventy", "severe", "severely",
            "sewage", "sewing", "shade", "shadow", "shaft", "shake", "shallow", "shame", "shampoo", "shape",
            "sharp", "sharply", "shatter", "shave", "sheep", "sheer", "sheet", "shelf", "shell", "shelter",
            "shepherd", "sheriff", "shield", "shift", "shine", "shiny", "shipping", "shirt", "shiver", "shock",
            "shoot", "shooting", "shopping", "shore", "shortage", "shortly", "shorts", "shoulder", "shout", "shove",
            "shovel", "shower", "shrimp", "shrink", "shrug", "shuffle", "shuttle", "sibling", "sickness", "sidewalk",
            "siege", "sight", "signal", "signature", "significance", "significant", "significantly", "silence", "silent", "silicon",
            "silly", "silver", "similar", "similarly", "simplify", "simply", "simulate", "simultaneous", "sincere", "sincerely",
            "singer", "singing", "sink", "siren", "situated", "situation", "sixteen", "sixth", "sixty", "skate",
            "skeleton", "sketch", "skiing", "skill", "skilled", "skillful", "skinny", "skirt", "skull", "slang",
            "slash", "slate", "slaughter", "slave", "slavery", "sleep", "sleepy", "sleeve", "slender", "slice",
            "slide", "slight", "slightly", "slime", "sling", "slipper", "slippery", "slogan", "slope", "slowly",
            "slumber", "smart", "smash", "smell", "smile", "smoke", "smoking", "smooth", "smoothly", "smuggle",
            "snack", "snail", "snake", "snatch", "sneak", "sneaker", "sneeze", "sniff", "snore", "snowy",
            "soccer", "socialist", "society", "socket", "sodium", "softball", "soften", "softly", "software", "solar",
            "soldier", "solely", "solemn", "solid", "solitary", "solution", "solve", "somebody", "somehow", "someday",
            "somewhat", "somewhere", "soothe", "sophisticated", "soprano", "sorrow", "soundtrack", "source", "south", "southern",
            "souvenir", "sovereign", "spacecraft", "spacious", "spade", "spaghetti", "spanish", "spare", "spark", "sparkle",
            "sparrow", "spatial", "speaker", "specialist", "specialize", "specially", "species", "specific", "specifically", "specification",
            "specify", "specimen", "spectacle", "spectacular", "spectator", "spectrum", "speculate", "speech", "speed", "spell",
            "spelling", "spending", "sphere", "spice", "spicy", "spider", "spike", "spill", "spinach", "spinal",
            "spine", "spiral", "spirit", "spiritual", "spite", "splash", "splendid", "split", "spoil", "spokesman",
            "sponge", "sponsor", "spontaneous", "spoon", "sport", "spotlight", "spouse", "spray", "spread", "spring",
            "sprinkle", "sprint", "sprout", "squad", "square", "squash", "squat", "squeeze", "squirrel", "stable",
            "stack", "stadium", "staff", "stage", "stagger", "stain", "stair", "staircase", "stake", "stale",
            "stalk", "stall", "stamp", "stance", "standard", "standing", "standpoint", "staple", "starch", "stare",
            "stark", "starlight", "starter", "startle", "starve", "statement", "static", "station", "stationary", "stationery",
            "statistic", "statistical", "statistics", "statue", "status", "statute", "steady", "steak", "steal", "steam",
            "steel", "steep", "steer", "stellar", "stencil", "stereo", "stereotype", "sterile", "stern", "steward",
            "stick", "sticker", "sticky", "stiff", "stillness", "stimulate", "stimulus", "sting", "stink", "stint",
            "stipulate", "stitch", "stock", "stocking", "stomach", "stone", "stool", "stoop", "storage", "storm",
            "stormy", "stout", "stove", "straight", "straighten", "strain", "strait", "strand", "strange", "strangely",
            "stranger", "strangle", "strap", "strategic", "strategy", "straw", "strawberry", "stray", "streak", "stream",
            "strength", "strengthen", "strenuous", "stress", "stressful", "stretch", "strict", "strictly", "stride", "strife",
            "strike", "striking", "string", "strip", "stripe", "strive", "stroke", "stroll", "strongly", "structural",
            "structure", "struggle", "stubborn", "studio", "stumble", "stump", "stunt", "stupid", "sturdy", "stutter",
            "stylish", "subject", "subjective", "submarine", "submit", "subordinate", "subscribe", "subscription", "subsequent", "subsequently",
            "subsidy", "substance", "substantial", "substitute", "subtle", "subtract", "suburb", "suburban", "subway", "succeed",
            "success", "successful", "successfully", "succession", "successive", "successor", "sudden", "suddenly", "suffer", "suffering",
            "sufficient", "sugar", "suggest", "suggestion", "suicide", "suitable", "suitcase", "suite", "sulfur", "summary",
            "summer", "summit", "summon", "sunday", "sunflower", "sunlight", "sunny", "sunrise", "sunset", "sunshine",
            "super", "superb", "superficial", "superintendent", "superior", "supermarket", "supervise", "supervision", "supervisor", "supper",
            "supplement", "supplier", "supply", "supporter", "suppose", "supposed", "suppress", "supreme", "surely", "surface",
            "surge", "surgeon", "surgery", "surname", "surplus", "surprise", "surprised", "surprising", "surprisingly", "surrender",
            "surround", "surrounding", "surveillance", "survey", "survival", "survive", "survivor", "suspect", "suspend", "suspense",
            "suspicion", "suspicious", "sustain", "sustainable", "swallow", "swamp", "swarm", "swear", "sweat", "sweater",
            "sweep", "sweet", "sweetheart", "swell", "swift", "swimming", "swing", "switch", "sword", "syllable",
            "symbol", "symbolic", "symmetry", "sympathetic", "sympathy", "symphony", "symptom", "syndrome", "syntax", "synthesis",
            "synthetic", "syrup", "systematic", "tablet", "tackle", "tactic", "tailor", "talent", "talented", "tangerine",
            "tangle", "tanker", "target", "tariff", "taste", "tasty", "tattoo", "tavern", "taxpayer", "teacher",
            "teaching", "teacup", "teammate", "teapot", "tease", "technical", "technician", "technique", "technological", "technology",
            "tedious", "teenage", "teenager", "telegram", "telegraph", "telephone", "telescope", "television", "temper", "temperature",
            "temple", "temporary", "tempt", "temptation", "tenant", "tendency", "tender", "tennis", "tenor", "tense",
            "tension", "tentative", "tenth", "terminal", "terminate", "terrace", "terrain", "terrible", "terribly", "terrific",
            "terrify", "territory", "terror", "terrorism", "terrorist", "testament", "testify", "testimony", "testing", "textbook",
            "textile", "texture", "thankful", "theater", "theatre", "theft", "theme", "theology", "theoretical", "theory",
            "therapist", "therapy", "thereby", "therefore", "thermal", "thermometer", "thesis", "thick", "thicken", "thickness",
            "thief", "thigh", "thimble", "thinker", "thirst", "thirsty", "thirteen", "thirty", "thorough", "thoroughly",
            "thoughtful", "thrash", "thread", "threat", "threaten", "threshold", "thrift", "thrill", "thriller", "thrive",
            "throat", "throne", "throttle", "throughout", "throw", "thrust", "thumb", "thump", "thunder", "thunderstorm",
            "thursday", "ticket", "tickle", "tidal", "tiger", "tight", "tighten", "tightly", "timber", "timely",
            "timing", "timid", "tinker", "tinsel", "tiptoe", "tired", "tissue", "title", "toast", "toaster",
            "tobacco", "toddler", "toenail", "toilet", "token", "tolerance", "tolerant", "tolerate", "tomato", "tombstone",
            "tongue", "tonic", "toolbox", "tooth", "toothache", "toothbrush", "toothpaste", "topic", "topical", "topple",
            "torch", "torment", "tornado", "torpedo", "torrent", "tortoise", "torture", "totally", "touchdown", "tough",
            "tourism", "tourist", "tournament", "towel", "tower", "toxic", "trace", "tractor", "trademark", "trader",
            "trading", "tradition", "traditional", "traditionally", "traffic", "tragedy", "tragic", "trail", "trailer", "trainee",
            "trainer", "training", "trait", "traitor", "tramp", "trample", "trance", "tranquil", "transact", "transaction",
            "transcript", "transfer", "transform", "transformation", "transit", "transition", "translate", "translation", "translator", "transmission",
            "transmit", "transparent", "transplant", "transport", "transportation", "transpose", "trash", "trauma", "traumatic", "traveler",
            "traveller", "traverse", "treacherous", "tread", "treason", "treasure", "treasurer", "treasury", "treatment", "treaty",
            "treble", "tremble", "tremendous", "trench", "trend", "trendy", "trial", "triangle", "tribal", "tribe",
            "tribunal", "tribute", "trick", "trickle", "tricky", "tricycle", "trigger", "trillion", "trilogy", "trinity",
            "trinket", "triple", "triumph", "triumphant", "trivial", "trolley", "trombone", "troop", "trophy", "tropic",
            "tropical", "troublesome", "trough", "troupe", "trousers", "trout", "trowel", "truant", "truce", "truck",
            "trudge", "truly", "trumpet", "trundle", "trunk", "trustee", "trustworthy", "truthful", "tuesday", "tuition",
            "tulip", "tumble", "tumor", "tumour", "tumult", "tundra", "tuner", "tunic", "tunnel", "turban",
            "turbine", "turbulent", "turmoil", "turnip", "turnover", "turquoise", "turret", "turtle", "tutor", "tutorial",
            "tuxedo", "twang", "tweak", "tweed", "tweet", "tweezers", "twelfth", "twilight", "twine", "twinge",
            "twinkle", "twirl", "twist", "twitch", "twitter", "tycoon", "typhoon", "typical", "typically", "typist",
            "tyranny", "tyrant", "ultimate", "ultimately", "umbrella", "umpire", "unable", "unanimous", "unaware", "unbelievable",
            "uncertain", "uncertainty", "uncle", "uncomfortable", "uncommon", "unconscious", "undergo", "undergraduate", "underground", "underline",
            "underlying", "undermine", "underneath", "understanding", "undertake", "undertaking", "underwear", "undoubtedly", "uneasy", "unemployed",
            "unemployment", "unexpected", "unfair", "unfamiliar", "unfortunate", "unfortunately", "unhappy", "unhealthy", "uniform", "unify",
            "union", "unique", "unite", "united", "unity", "universal", "universe", "university", "unjust", "unkind",
            "unknown", "unless", "unlike", "unlikely", "unlimited", "unload", "unlock", "unlucky", "unnecessary", "unpack",
            "unpleasant", "unpopular", "unpredictable", "unreasonable", "unrest", "unsafe", "unsatisfactory", "unseen", "unselfish", "unstable",
            "unsteady", "unsuccessful", "unsuitable", "unsure", "untidy", "untie", "unusual", "unusually", "unveil", "unwanted",
            "unwelcome", "unwell", "unwilling", "unwind", "unwise", "unworthy", "unwrap", "upbeat", "upbringing", "upcoming",
            "update", "upgrade", "upheaval", "uphill", "uphold", "upkeep", "uplift", "upload", "upper", "upright",
            "uprising", "uproar", "uproot", "upset", "upside", "upstairs", "upstream", "uptake", "uptown", "upturn",
            "upward", "upwards", "uranium", "urban", "urchin", "urgency", "urgent", "urinal", "urine", "usage",
            "useful", "useless", "user", "usher", "utensil", "utility", "utilize", "utilise", "utmost", "utopia",
            "utter", "utterance", "utterly", "vacancy", "vacant", "vacation", "vaccinate", "vaccination", "vaccine", "vacuum",
            "vague", "vaguely", "vainly", "valet", "valiant", "valid", "validate", "validity", "valley", "valor",
            "valour", "valuable", "valuation", "valve", "vampire", "vandal", "vanilla", "vanish", "vanity", "vantage",
            "vapor", "vapour", "variable", "variance", "variant", "variation", "varied", "variety", "various", "varnish",
            "varsity", "vascular", "vassal", "vastly", "vault", "vector", "vegetable", "vegetarian", "vegetation", "vehement",
            "vehicle", "velocity", "velvet", "vending", "vendor", "veneer", "venerable", "vengeance", "venison", "venom",
            "venomous", "ventilate", "ventilation", "venture", "venue", "veranda", "verbal", "verbatim", "verdict", "verge",
            "verify", "vermin", "vernacular", "versatile", "verse", "version", "versus", "vertebra", "vertical", "vertigo",
            "vessel", "vestige", "veteran", "veterinarian", "veterinary", "viable", "viaduct", "vibrant", "vibrate", "vibration",
            "vicar", "vicinity", "vicious", "victim", "victor", "victorious", "victory", "videotape", "viewer", "viewpoint",
            "vigil", "vigilance", "vigilant", "vigor", "vigorous", "vigour", "viking", "villa", "village", "villager",
            "villain", "vindicate", "vinegar", "vineyard", "vintage", "viola", "violate", "violation", "violence", "violent",
            "violently", "violet", "violin", "violinist", "viper", "viral", "virgin", "virtual", "virtually", "virtue",
            "virtuous", "virus", "viscous", "visibility", "visible", "visibly", "vision", "visionary", "visitor", "visor",
            "vista", "visual", "visualize", "visualise", "vital", "vitality", "vitally", "vitamin", "vivid", "vividly",
            "vixen", "vocabulary", "vocal", "vocation", "vocational", "vodka", "vogue", "voicemail", "volatile", "volcanic",
            "volcano", "volley", "volleyball", "voltage", "volume", "voluntary", "volunteer", "vomit", "voodoo", "voracious",
            "vortex", "voter", "voting", "vouch", "voucher", "vowel", "voyage", "vulgar", "vulnerable", "vulture",
            "waddle", "waffle", "wager", "wagon", "waist", "waistcoat", "waiter", "waitress", "waive", "waiver",
            "waken", "walker", "walkway", "wallet", "wallop", "wallow", "wallpaper", "walnut", "walrus", "waltz",
            "wander", "wanderer", "waning", "wanton", "warble", "warden", "wardrobe", "warehouse", "warfare", "warhead",
            "warily", "warlike", "warlock", "warlord", "warmly", "warmth", "warning", "warrant", "warranty", "warren",
            "warrior", "warship", "wartime", "washable", "washbasin", "washer", "washing", "wasteful", "wasteland", "watchful",
            "watchmaker", "watchman", "waterfall", "waterfront", "watering", "waterlog", "watermark", "watermelon", "waterproof", "watershed",
            "watertight", "waterway", "watery", "wattage", "waver", "waxwork", "wayfarer", "waylay", "wayside", "wayward",
            "weaken", "weakling", "weakly", "weakness", "wealth", "wealthy", "weapon", "weaponry", "wearable", "wearily",
            "weariness", "wearisome", "weary", "weasel", "weather", "weatherman", "weave", "weaver", "webbing", "webinar",
            "website", "wedding", "wedge", "wedlock", "wednesday", "weekly", "weeping", "weigh", "weightless", "weighty",
            "weird", "weirdo", "welder", "welfare", "wellbeing", "wellness", "welter", "wench", "western", "westerner",
            "westward", "wetland", "wetsuit", "whack", "whale", "whaler", "whaling", "wharf", "wheat", "wheedle",
            "wheel", "wheelbarrow", "wheelchair", "wheeler", "wheeze", "whelp", "whence", "whenever", "whereas", "whereby",
            "wherein", "whereof", "whereupon", "wherever", "wherry", "whetstone", "whiff", "whilst", "whimper", "whimsical",
            "whimsy", "whine", "whinny", "whiplash", "whippet", "whirl", "whirlpool", "whirlwind", "whisk", "whisker",
            "whiskey", "whisky", "whisper", "whistle", "whiten", "whiteness", "whitewash", "whither", "whiting", "whitish",
            "whittle", "whizz", "whoever", "wholesale", "wholesaler", "wholesome", "wholly", "whoop", "whooping", "whopper",
            "whopping", "whorl", "wicked", "wickedly", "wickedness", "wicker", "wicket", "widen", "widespread", "widow",
            "widower", "width", "wield", "wiener", "wiggle", "wigwam", "wildcat", "wilderness", "wildfire", "wildlife",
            "wildly", "wildness", "wilful", "willful", "willing", "willingly", "willingness", "willow", "willowy", "willpower",
            "wimple", "wince", "winch", "windbag", "windbreak", "windfall", "winding", "windlass", "windmill", "windowpane",
            "windowsill", "windpipe", "windscreen", "windshield", "windsock", "windswept", "windward", "windy", "winery", "wingspan",
            "winkle", "winner", "winning", "winnow", "winsome", "winter", "wintertime", "wintry", "wiper", "wireless",
            "wiring", "wisdom", "wisely", "wishful", "wisp", "wispy", "wistful", "witch", "witchcraft", "withdraw",
            "withdrawal", "wither", "withhold", "withstand", "witless", "witness", "witticism", "wittily", "witty", "wizard",
            "wizardry", "wobble", "wobbly", "woeful", "woefully", "wolfish", "wolverine", "womanhood", "womankind", "womanly",
            "wombat", "wonderful", "wonderfully", "wonderland", "wondrous", "wonted", "wooden", "woodland", "woodpecker", "woodpile",
            "woodshed", "woodwork", "woody", "woolen", "woollen", "woolly", "wording", "wordless", "wordplay", "wordy",
            "workable", "workaday", "workaholic", "workbench", "workbook", "workday", "worker", "workforce", "workhorse", "workhouse",
            "workload", "workman", "workmanship", "workout", "workplace", "workroom", "worksheet", "workshop", "workspace", "workstation",
            "worktop", "worldwide", "worldly", "wormhole", "wormwood", "worn", "worried", "worrier", "worrisome", "worsen",
            "worship", "worshipper", "worsted", "worthless", "worthwhile", "worthy", "would", "wound", "wrangle", "wrapper",
            "wrapping", "wrath", "wrathful", "wreak", "wreath", "wreathe", "wreck", "wreckage", "wrecker", "wrench",
            "wrest", "wrestle", "wrestler", "wrestling", "wretch", "wretched", "wriggle", "wring", "wringer", "wrinkle",
            "wrinkly", "wrist", "wristband", "wristwatch", "writer", "writhe", "wrongdoer", "wrongdoing", "wrongful", "wrongly",
            "wrought", "wryly", "yacht", "yachting", "yachtsman", "yahoo", "yankee", "yardage", "yardstick", "yarrow",
            "yawning", "yearbook", "yearling", "yearly", "yearn", "yearning", "yeast", "yelling", "yellowish", "yeoman",
            "yesteryear", "yield", "yielding", "yodel", "yogurt", "yoghurt", "yokel", "yonder", "younger", "youngest",
            "youngster", "yours", "yourselves", "youth", "youthful", "yowl", "yucca", "yuletide", "yummy", "zealot",
            "zealous", "zebra", "zenith", "zephyr", "zeppelin", "zigzag", "zillion", "zipper", "zircon", "zodiac",
            "zombie", "zonal", "zoning", "zoological", "zoologist", "zoology", "zucchini"
        };
        for (String w : tier2) {
            if (!COMMON_ENGLISH_WEIGHTS.containsKey(w)) {
                COMMON_ENGLISH_WEIGHTS.put(w, 30);
            }
        }
    }

    private static volatile Map<String, List<String>> sPhoneticCommonIndex;

    private static Map<String, List<String>> getPhoneticCommonIndex() {
        Map<String, List<String>> index = sPhoneticCommonIndex;
        if (index != null) {
            return index;
        }
        final Map<String, List<String>> built = new HashMap<>();
        for (final String word : COMMON_ENGLISH_WEIGHTS.keySet()) {
            final PhoneticProfile profile = buildPhoneticProfile(word);
            for (final String consKey : profile.consKeys) {
                if (!consKey.isEmpty()) {
                    List<String> bucket = built.get(consKey);
                    if (bucket == null) {
                        bucket = new ArrayList<>();
                        built.put(consKey, bucket);
                    }
                    bucket.add(word);
                }
            }
        }
        sPhoneticCommonIndex = built;
        return built;
    }

    private static final class PhoneticProfile {
        final List<String> consKeys;
        final List<String> vowelKeys;

        PhoneticProfile(final List<String> consKeys, final List<String> vowelKeys) {
            this.consKeys = consKeys;
            this.vowelKeys = vowelKeys;
        }
    }

    private static boolean isVowelChar(final char c) {
        return c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u' || c == 'y';
    }

    private static void appendCons(final StringBuilder consOut, final StringBuilder vowOut, final String s) {
        for (int k = 0; k < s.length(); k++) {
            final char c = s.charAt(k);
            if (consOut.length() == 0 || consOut.charAt(consOut.length() - 1) != c) {
                consOut.append(c);
            }
            final char lower = Character.toLowerCase(c);
            if (vowOut.length() == 0 || vowOut.charAt(vowOut.length() - 1) != lower) {
                vowOut.append(lower);
            }
        }
    }

    private static void appendVowel(final StringBuilder consOut, final StringBuilder vowOut, final char v) {
        if (consOut.length() == 0 && vowOut.length() == 0) {
            consOut.append('A'); // Preserve initial vowel onset (e.g., "enough" vs "knife")
        }
        if (vowOut.length() == 0 || vowOut.charAt(vowOut.length() - 1) != v) {
            vowOut.append(v);
        }
    }

    /**
     * Builds primary and alternate English phonetic keys:
     * - consKeys: consonant-skeleton keys (handles silent letters, ph/f, gh, ch/k, soft c/g, tion/shun, etc.)
     * - vowelKeys: consonant + broad vowel-sound keys (distinguishes phone vs fine, night vs note, school vs skull)
     */
    private static PhoneticProfile buildPhoneticProfile(final String word) {
        final String w = word.toLowerCase(Locale.ROOT);
        final List<String> consKeys = new ArrayList<>(4);
        final List<String> vowelKeys = new ArrayList<>(4);
        if (w.isEmpty()) {
            consKeys.add("");
            vowelKeys.add("");
            return new PhoneticProfile(consKeys, vowelKeys);
        }

        final int n = w.length();
        for (int mode = 0; mode < 4; mode++) {
            final boolean alt1 = (mode & 1) != 0; // ch->K, gh->F, sch->X, -ture->XR, ou->U, eigh->I
            final boolean alt2 = (mode & 2) != 0; // soft g->G, silent leading h, su->X, sw->S, isl->iL
            final StringBuilder cOut = new StringBuilder(n);
            final StringBuilder vOut = new StringBuilder(n);
            int i = 0;

            if (n >= 2) {
                if (w.startsWith("kn") || w.startsWith("gn") || w.startsWith("pn")) {
                    i = 1;
                } else if (w.startsWith("wr") || w.startsWith("rh")) {
                    appendCons(cOut, vOut, "R");
                    i = 2;
                } else if (w.startsWith("ps")) {
                    appendCons(cOut, vOut, "S");
                    i = 2;
                } else if (w.startsWith("pt")) {
                    appendCons(cOut, vOut, "T");
                    i = 2;
                } else if (w.startsWith("wh")) {
                    appendCons(cOut, vOut, (n >= 3 && w.charAt(2) == 'o') ? "H" : "W");
                    i = 2;
                } else if (w.charAt(0) == 'x') {
                    appendCons(cOut, vOut, "S");
                    i = 1;
                } else if (alt2 && w.charAt(0) == 'h' && isVowelChar(w.charAt(1))) {
                    i = 1; // silent leading h (hour, honest, honor)
                } else if (alt2 && w.startsWith("isl")) {
                    appendVowel(cOut, vOut, 'I');
                    appendCons(cOut, vOut, "L");
                    i = 3;
                }
            }

            while (i < n) {
                final char ch = w.charAt(i);
                final int rem = n - i;

                if (rem >= 5 && (w.startsWith("tious", i) || w.startsWith("cious", i))) {
                    appendCons(cOut, vOut, "X");
                    appendVowel(cOut, vOut, 'e');
                    appendCons(cOut, vOut, "S");
                    i += 5;
                    continue;
                }
                if (rem >= 4 && (w.startsWith("tion", i) || w.startsWith("sion", i) || w.startsWith("cian", i))) {
                    appendCons(cOut, vOut, "X");
                    appendVowel(cOut, vOut, 'e');
                    appendCons(cOut, vOut, "N");
                    i += 4;
                    continue;
                }
                if (i > 0 && rem >= 4 && w.startsWith("ture", i)) {
                    appendCons(cOut, vOut, alt1 ? "X" : "T");
                    appendVowel(cOut, vOut, alt1 ? 'e' : 'U');
                    appendCons(cOut, vOut, "R");
                    i += 4;
                    continue;
                }
                if (rem >= 4 && w.startsWith("ough", i)) {
                    if (alt1) {
                        appendVowel(cOut, vOut, 'u');
                        appendCons(cOut, vOut, "F");
                    } else {
                        // Covers "though" (o), "thought" (o), and "through" (U when alt2)
                        appendVowel(cOut, vOut, alt2 ? 'U' : 'o');
                    }
                    i += 4;
                    continue;
                }
                if (rem >= 4 && w.startsWith("augh", i)) {
                    if (alt1) {
                        appendVowel(cOut, vOut, 'a');
                        appendCons(cOut, vOut, "F");
                    } else {
                        appendVowel(cOut, vOut, 'o');
                    }
                    i += 4;
                    continue;
                }
                if (rem >= 4 && w.startsWith("eigh", i)) {
                    appendVowel(cOut, vOut, alt1 ? 'I' : 'A'); // height vs weight
                    i += 4;
                    continue;
                }
                if (rem >= 3 && w.startsWith("igh", i)) {
                    appendVowel(cOut, vOut, 'I');
                    i += 3;
                    continue;
                }
                if (rem >= 3 && w.startsWith("sch", i)) {
                    appendCons(cOut, vOut, alt1 ? "X" : "SK");
                    i += 3;
                    continue;
                }
                if (rem >= 3 && w.startsWith("dg", i) && "eiy".indexOf(w.charAt(i + 2)) >= 0) {
                    appendCons(cOut, vOut, "J");
                    i += 2;
                    continue;
                }
                if (rem >= 3 && w.startsWith("tch", i)) {
                    appendCons(cOut, vOut, "X");
                    i += 3;
                    continue;
                }
                if (rem >= 2 && w.startsWith("ph", i)) {
                    appendCons(cOut, vOut, "F");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("sh", i)) {
                    appendCons(cOut, vOut, "X");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("th", i)) {
                    appendCons(cOut, vOut, "0");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("ch", i)) {
                    appendCons(cOut, vOut, alt1 ? "K" : "X");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("ck", i)) {
                    appendCons(cOut, vOut, "K");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("qu", i)) {
                    appendCons(cOut, vOut, "KW");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("gh", i)) {
                    if (i == 0) {
                        appendCons(cOut, vOut, "G");
                    } else if (alt1 && isVowelChar(w.charAt(i - 1))) {
                        appendCons(cOut, vOut, "F");
                    }
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("gn", i) && (rem == 2 || !isVowelChar(w.charAt(i + 2)))) {
                    appendCons(cOut, vOut, "N");
                    i += 2;
                    continue;
                }
                if (rem >= 3 && w.startsWith("sc", i) && "eiy".indexOf(w.charAt(i + 2)) >= 0) {
                    appendCons(cOut, vOut, "S");
                    i += 2;
                    continue;
                }
                if (i > 0 && rem >= 3 && (
                        ((w.startsWith("ti", i) || w.startsWith("ci", i) || w.startsWith("si", i))
                                && "aou".indexOf(w.charAt(i + 2)) >= 0)
                        || (w.startsWith("ce", i) && w.charAt(i + 2) == 'a'))) {
                    appendCons(cOut, vOut, "X");
                    i += 2;
                    continue;
                }
                if (alt2 && i == 0 && rem >= 3 && w.startsWith("su")) {
                    appendCons(cOut, vOut, "X");
                    appendVowel(cOut, vOut, 'u');
                    i += 2;
                    continue;
                }
                if (alt2 && rem >= 2 && w.startsWith("sw", i)) {
                    appendCons(cOut, vOut, "S");
                    i += 2;
                    continue;
                }
                if (rem == 2 && (w.startsWith("mb", i) || w.startsWith("mn", i))) {
                    appendCons(cOut, vOut, "M");
                    i += 2;
                    continue;
                }
                if (rem >= 2 && w.startsWith("bt", i)) {
                    appendCons(cOut, vOut, "T");
                    i += 2;
                    continue;
                }

                // Vowel digraphs
                if (rem >= 2) {
                    if (w.startsWith("ee", i) || w.startsWith("ea", i)
                            || w.startsWith("ie", i) || w.startsWith("ei", i)) {
                        appendVowel(cOut, vOut, 'E');
                        i += 2;
                        continue;
                    }
                    if (w.startsWith("oo", i) || w.startsWith("ew", i)
                            || w.startsWith("ue", i) || w.startsWith("ui", i)) {
                        appendVowel(cOut, vOut, 'U');
                        i += 2;
                        continue;
                    }
                    if (w.startsWith("ai", i) || w.startsWith("ay", i) || w.startsWith("ey", i)) {
                        appendVowel(cOut, vOut, 'A');
                        i += 2;
                        continue;
                    }
                    if (w.startsWith("oa", i) || w.startsWith("ow", i) || w.startsWith("oe", i)
                            || w.startsWith("au", i) || w.startsWith("aw", i)
                            || w.startsWith("oi", i) || w.startsWith("oy", i)) {
                        appendVowel(cOut, vOut, 'o');
                        i += 2;
                        continue;
                    }
                    if (w.startsWith("ou", i)) {
                        appendVowel(cOut, vOut, alt1 ? 'U' : 'o');
                        i += 2;
                        continue;
                    }
                    if ((w.startsWith("er", i) || w.startsWith("ir", i) || w.startsWith("ur", i))
                            && (rem == 2 || !isVowelChar(w.charAt(i + 2)))) {
                        appendVowel(cOut, vOut, 'e');
                        appendCons(cOut, vOut, "R");
                        i += 2;
                        continue;
                    }
                }

                // Single vowels (with magic silent-e handling: nite->nIt, wate->wAt, fone->fon)
                if (isVowelChar(ch)) {
                    if (ch == 'e' && i == n - 1 && n >= 3 && !isVowelChar(w.charAt(i - 1))) {
                        i++;
                        continue;
                    }
                    if (ch == 'y') {
                        if (i == 0 && n > 1 && isVowelChar(w.charAt(1))) {
                            appendCons(cOut, vOut, "Y");
                        } else {
                            appendVowel(cOut, vOut, 'I');
                        }
                    } else if (i + 2 == n - 1 && w.charAt(n - 1) == 'e' && !isVowelChar(w.charAt(i + 1))) {
                        // Magic-e long vowel (e.g., "nite" -> I, "wate" -> A, "fone" -> o, "skule" -> U)
                        if (ch == 'a') {
                            appendVowel(cOut, vOut, 'A');
                        } else if (ch == 'i') {
                            appendVowel(cOut, vOut, 'I');
                        } else if (ch == 'u') {
                            appendVowel(cOut, vOut, 'U');
                        } else if (ch == 'e') {
                            appendVowel(cOut, vOut, 'E');
                        } else {
                            appendVowel(cOut, vOut, 'o');
                        }
                    } else if (ch == 'u' && i == n - 1) {
                        appendVowel(cOut, vOut, 'U');
                    } else {
                        appendVowel(cOut, vOut, ch);
                    }
                    i++;
                    continue;
                }

                if (ch == 'c') {
                    appendCons(cOut, vOut, (i + 1 < n && "eiy".indexOf(w.charAt(i + 1)) >= 0) ? "S" : "K");
                } else if (ch == 'g') {
                    if (i + 1 < n && "eiy".indexOf(w.charAt(i + 1)) >= 0) {
                        appendCons(cOut, vOut, alt2 ? "G" : "J");
                    } else {
                        appendCons(cOut, vOut, "G");
                    }
                } else if (ch == 'h') {
                    if (i + 1 < n && isVowelChar(w.charAt(i + 1)) && (i == 0 || !isVowelChar(w.charAt(i - 1)))) {
                        appendCons(cOut, vOut, "H");
                    }
                } else if (ch == 'q') {
                    appendCons(cOut, vOut, "K");
                } else if (ch == 'w') {
                    if (i + 1 < n && isVowelChar(w.charAt(i + 1))) {
                        appendCons(cOut, vOut, "W");
                    }
                } else if (ch == 'x') {
                    appendCons(cOut, vOut, "KS");
                } else if (ch == 'z') {
                    appendCons(cOut, vOut, "S");
                } else if (ch >= 'a' && ch <= 'z') {
                    appendCons(cOut, vOut, String.valueOf(Character.toUpperCase(ch)));
                }
                i++;
            }

            final String ck = cOut.toString();
            final String vk = vOut.toString();
            if (!consKeys.contains(ck)) {
                consKeys.add(ck);
            }
            if (!vowelKeys.contains(vk)) {
                vowelKeys.add(vk);
            }
        }
        return new PhoneticProfile(consKeys, vowelKeys);
    }

    private static int minPhoneticDistance(final List<String> aKeys, final List<String> bKeys) {
        int best = Integer.MAX_VALUE;
        for (int i = 0; i < aKeys.size(); i++) {
            final String a = aKeys.get(i);
            for (int j = 0; j < bKeys.size(); j++) {
                final int d = levenshteinDistance(a, bKeys.get(j));
                if (d < best) {
                    best = d;
                    if (best == 0) {
                        return 0;
                    }
                }
            }
        }
        return best;
    }

    private static boolean isSingleAdjacentTransposition(final String a, final String b) {
        if (a.length() != b.length() || a.length() < 2) {
            return false;
        }
        int firstDiff = -1;
        for (int i = 0; i < a.length(); i++) {
            if (a.charAt(i) != b.charAt(i)) {
                if (firstDiff < 0) {
                    firstDiff = i;
                } else if (i == firstDiff + 1
                        && a.charAt(firstDiff) == b.charAt(i)
                        && a.charAt(i) == b.charAt(firstDiff)) {
                    for (int k = i + 1; k < a.length(); k++) {
                        if (a.charAt(k) != b.charAt(k)) {
                            return false;
                        }
                    }
                    return true;
                } else {
                    return false;
                }
            }
        }
        return false;
    }

    private static String matchWordCase(final String referenceWord, final String targetWord) {
        if (TextUtils.isEmpty(referenceWord) || TextUtils.isEmpty(targetWord)) {
            return targetWord;
        }
        if (isAllUpperCaseWord(referenceWord)) {
            return targetWord.toUpperCase(Locale.ROOT);
        }
        if (Character.isUpperCase(referenceWord.charAt(0))) {
            return Character.toUpperCase(targetWord.charAt(0)) + targetWord.substring(1);
        }
        return targetWord;
    }

    private static int levenshteinDistance(final String a, final String b) {
        final int n = a.length();
        final int m = b.length();
        int[] prev = new int[m + 1];
        int[] curr = new int[m + 1];
        for (int j = 0; j <= m; j++) {
            prev[j] = j;
        }
        for (int i = 1; i <= n; i++) {
            curr[0] = i;
            final char ca = a.charAt(i - 1);
            for (int j = 1; j <= m; j++) {
                final int cost = (ca == b.charAt(j - 1)) ? 0 : 1;
                curr[j] = Math.min(Math.min(curr[j - 1] + 1, prev[j] + 1), prev[j - 1] + cost);
            }
            int[] tmp = prev;
            prev = curr;
            curr = tmp;
        }
        return prev[m];
    }

    private static boolean isPlainLetters(final String word) {
        for (int i = 0; i < word.length(); i++) {
            if (!Character.isLetter(word.charAt(i))) {
                return false;
            }
        }
        return true;
    }

    private static boolean isAllUpperCaseWord(final String word) {
        if (word.length() < 2) {
            return false;
        }
        for (int i = 0; i < word.length(); i++) {
            char c = word.charAt(i);
            if (!Character.isLetter(c) || !Character.isUpperCase(c)) {
                return false;
            }
        }
        return true;
    }

    private static int scoreSpellingCandidate(final String typedWord, final PhoneticProfile typedProfile,
            final String candidate, final int rankIndex) {
        final String typedLower = typedWord.toLowerCase(Locale.ROOT);
        final String candLower = candidate.toLowerCase(Locale.ROOT);
        final PhoneticProfile candProfile = buildPhoneticProfile(candLower);

        final int consDist = minPhoneticDistance(typedProfile.consKeys, candProfile.consKeys);
        final int vowelDist = minPhoneticDistance(typedProfile.vowelKeys, candProfile.vowelKeys);
        final int editDist = levenshteinDistance(typedLower, candLower);

        int score = 0;
        // Consonant skeleton similarity is the primary phonetic signal
        if (consDist == 0) {
            score += 80;
        } else if (consDist == 1) {
            score += 28;
        } else {
            score -= consDist * 26;
        }

        // Vowel-aware phonetic similarity breaks ties (e.g., phone vs fine, night vs note, school vs skull)
        if (vowelDist == 0) {
            score += 70;
        } else if (vowelDist == 1) {
            score += 18;
        } else {
            score -= vowelDist * 16;
        }

        // Dictionary suggestion rank (rankIndex == -1 means pulled from the phonetic index)
        if (rankIndex >= SuggestedWords.INDEX_OF_AUTO_CORRECTION) {
            score += Math.max(0, 34 - rankIndex * 5);
        } else {
            score -= 8;
        }

        final Integer commonBonus = COMMON_ENGLISH_WEIGHTS.get(candLower);
        if (commonBonus != null) {
            score += commonBonus;
        }

        // Lighter character-edit weight so phonetic respellings (fone->phone, enuff->enough) can win
        score -= editDist * 6;

        // Preserve obvious single adjacent-letter typing slips (e.g., teh->the, wrold->world)
        if (rankIndex >= SuggestedWords.INDEX_OF_AUTO_CORRECTION
                && rankIndex <= 2
                && isSingleAdjacentTransposition(typedLower, candLower)) {
            score += (rankIndex == SuggestedWords.INDEX_OF_AUTO_CORRECTION) ? 120 : 80;
        }

        if (!isAllUpperCaseWord(typedWord) && isAllUpperCaseWord(candidate)) {
            score -= 20;
        }
        if (Math.abs(typedWord.length() - candidate.length()) > 3) {
            score -= 15;
        }
        return score;
    }

    private static boolean isSinglePlainWord(@Nullable final String word) {
        return !TextUtils.isEmpty(word) && isPlainLetters(word);
    }

    @Nullable
    private String findSpellingCorrection(final String typedWord, final SuggestedWords suggestedWords) {
        if (!isSinglePlainWord(typedWord) || suggestedWords == null || suggestedWords.isEmpty()) {
            return null;
        }
        final String typedLower = typedWord.toLowerCase(Locale.ROOT);
        // Never start a challenge if the typed word itself is already valid
        if (suggestedWords.getTypedWordValid() || COMMON_ENGLISH_WEIGHTS.containsKey(typedLower)) {
            return null;
        }

        final PhoneticProfile typedProfile = buildPhoneticProfile(typedLower);
        final Map<String, String> candidateWords = new HashMap<>();
        final Map<String, Integer> candidateRanks = new HashMap<>();

        // 1. Gather up to 10 single-word candidates from mSuggest
        final int maxCheck = Math.min(suggestedWords.size(), 10);
        for (int i = SuggestedWords.INDEX_OF_AUTO_CORRECTION; i < maxCheck; i++) {
            final String candidate = suggestedWords.getWord(i);
            if (!isSinglePlainWord(candidate) || typedWord.equalsIgnoreCase(candidate)) {
                continue;
            }
            final String candLower = candidate.toLowerCase(Locale.ROOT);
            if (!candidateWords.containsKey(candLower)) {
                candidateWords.put(candLower, candidate);
                candidateRanks.put(candLower, i);
            }
        }

        // 2. Augment with exact consonant-phonetic matches from COMMON_ENGLISH_WEIGHTS
        final Map<String, List<String>> phoneticIndex = getPhoneticCommonIndex();
        final int maxVowelDistForIndex = Math.max(1, typedWord.length() / 3);
        for (final String consKey : typedProfile.consKeys) {
            final List<String> matches = phoneticIndex.get(consKey);
            if (matches == null) {
                continue;
            }
            for (int j = 0; j < matches.size(); j++) {
                final String commonWord = matches.get(j);
                if (commonWord.equals(typedLower) || candidateWords.containsKey(commonWord)) {
                    continue;
                }
                final PhoneticProfile commonProfile = buildPhoneticProfile(commonWord);
                if (minPhoneticDistance(typedProfile.vowelKeys, commonProfile.vowelKeys) <= maxVowelDistForIndex) {
                    candidateWords.put(commonWord, matchWordCase(typedWord, commonWord));
                    candidateRanks.put(commonWord, -1);
                }
            }
        }

        String bestCandidate = null;
        int bestScore = Integer.MIN_VALUE;
        for (final Map.Entry<String, String> entry : candidateWords.entrySet()) {
            final String candLower = entry.getKey();
            final String candidate = entry.getValue();
            final int rank = candidateRanks.get(candLower);
            final int editDist = levenshteinDistance(typedLower, candLower);
            if (rank >= SuggestedWords.INDEX_OF_AUTO_CORRECTION
                    && editDist > Math.max(4, typedWord.length() / 2 + 2)) {
                continue;
            }
            final int score = scoreSpellingCandidate(typedWord, typedProfile, candidate, rank);
            if (score > bestScore) {
                bestScore = score;
                bestCandidate = candidate;
            }
        }

        if (bestCandidate != null) {
            return bestCandidate;
        }
        if (suggestedWords.size() > SuggestedWords.INDEX_OF_AUTO_CORRECTION) {
            final String fallback = suggestedWords.getWord(SuggestedWords.INDEX_OF_AUTO_CORRECTION);
            if (isSinglePlainWord(fallback) && !typedWord.equalsIgnoreCase(fallback)) {
                return fallback;
            }
        }
        return null;
    }

    private boolean startSpellingChallengeAtRange(String typedWord, String correctWord,
            int wordStart, int wordEnd, SettingsValues settingsValues) {
        if (!startSpellingChallenge(typedWord, correctWord, "", settingsValues)) {
            return false;
        }
        mSpellingWordStart = wordStart;
        mSpellingWordEnd = wordEnd;
        return true;
    }

    private boolean startSpellingChallenge(String typedWord, String correctWord,
            String separator, SettingsValues settingsValues) {
        if (!isSinglePlainWord(typedWord) || !isSinglePlainWord(correctWord)
                || typedWord.equalsIgnoreCase(correctWord)) {
            return false;
        }

        final String distractor = makeDistractor(correctWord, typedWord, settingsValues);
        if (!isSinglePlainWord(distractor)
                || distractor.equalsIgnoreCase(correctWord)
                || distractor.equalsIgnoreCase(typedWord)) {
            return false;
        }

        mIsSpellingLocked = true;
        mSpellingTypedWord = typedWord;
        mSpellingTargetWord = correctWord;
        mSpellingSeparator = separator;
        int cursorPos = mConnection.getExpectedSelectionEnd();
        if (cursorPos != Constants.NOT_A_CURSOR_POSITION) {
            mSpellingWordEnd = cursorPos - separator.length();
            mSpellingWordStart = Math.max(0, mSpellingWordEnd - typedWord.length());
        } else {
            mSpellingWordStart = -1;
            mSpellingWordEnd = -1;
        }

        ArrayList<String> options = new ArrayList<>();
        options.add(correctWord);
        options.add(typedWord);
        options.add(distractor);
        Collections.shuffle(options);

        // Index 0 is reserved by HeliBoard for KIND_TYPED; actual visible chips start at index 1
        SuggestedWordInfo typedInfo = new SuggestedWordInfo(
                "", "", SuggestedWords.MAX_SUGGESTIONS + 1,
                SuggestedWordInfo.KIND_TYPED, Dictionary.DICTIONARY_USER_TYPED,
                SuggestedWordInfo.NOT_AN_INDEX, SuggestedWordInfo.NOT_A_CONFIDENCE, null);

        ArrayList<SuggestedWordInfo> infos = new ArrayList<>();
        infos.add(typedInfo);
        for (int i = 0; i < options.size(); i++) {
            infos.add(new SuggestedWordInfo(
                    options.get(i), "", SuggestedWords.MAX_SUGGESTIONS - i,
                    SuggestedWordInfo.KIND_CORRECTION, Dictionary.DICTIONARY_USER_TYPED,
                    SuggestedWordInfo.NOT_AN_INDEX, SuggestedWordInfo.NOT_A_CONFIDENCE, null));
        }

        SuggestedWords challengeWords = new SuggestedWords(
                infos, null, typedInfo, false, false, false,
                InputStyle.TYPING, SuggestedWords.NOT_A_SEQUENCE_NUMBER);
        mSuggestedWords = challengeWords;
        mSuggestionStripViewAccessor.setSuggestions(challengeWords);
        mSuggestionStripViewAccessor.showSuggestionStrip();
        return true;
    }

    private String makeDistractor(final String correctWord, final String typedWord,
            final SettingsValues settingsValues) {
        final List<String> candidates = generateDistractorCandidates(correctWord, typedWord);
        final String guaranteedFallback = makeGuaranteedInvalidFallback(correctWord, typedWord);
        final SuggestedWords baseSuggestions = mSuggestedWords;

        // Fast pre-filter before querying mSuggest
        final List<String> unchecked = new ArrayList<>();
        final int maxChecks = Math.min(candidates.size(), 11);
        for (int i = 0; i < candidates.size() && unchecked.size() < maxChecks; i++) {
            final String candidate = candidates.get(i);
            final String lower = candidate.toLowerCase(Locale.ROOT);
            if (!COMMON_ENGLISH_WEIGHTS.containsKey(lower) && !isInSuggestedWords(lower, baseSuggestions)) {
                unchecked.add(candidate);
            }
        }
        unchecked.add(guaranteedFallback);

        // Single background check using the active dictionary via mSuggest
        final AsyncResultHolder<String> holder = new AsyncResultHolder<>("SpellingDistractor");
        mInputLogicHandler.getSuggestedWords(() -> {
            final Keyboard keyboard = KeyboardSwitcher.getInstance().getKeyboard();
            for (final String candidate : unchecked) {
                if (!isWordInDictionary(candidate, settingsValues, keyboard)) {
                    holder.set(candidate);
                    return;
                }
            }
            holder.set(guaranteedFallback);
        });

        final String picked = holder.get(null, Constants.GET_SUGGESTED_WORDS_TIMEOUT);
        return !TextUtils.isEmpty(picked) ? picked : guaranteedFallback;
    }

    private boolean isWordInDictionary(final String candidate,
            final SettingsValues settingsValues, @Nullable final Keyboard keyboard) {
        final String lower = candidate.toLowerCase(Locale.ROOT);
        if (COMMON_ENGLISH_WEIGHTS.containsKey(lower)) {
            return true;
        }
        if (keyboard == null) {
            return false;
        }
        final WordComposer tempComposer = new WordComposer();
        final int[] codePoints = StringUtils.toCodePointArray(lower);
        tempComposer.setComposingWord(codePoints, getCoordinatesForCurrentKeyboard(codePoints));
        try {
            final SuggestedWords sw = mSuggest.getSuggestedWords(
                    tempComposer,
                    null,
                    NgramContext.BEGINNING_OF_SENTENCE,
                    keyboard,
                    settingsValues.mSettingsValuesForSuggestion,
                    true /* autoCorrectEnabled */,
                    InputStyle.TYPING,
                    SuggestedWords.NOT_A_SEQUENCE_NUMBER);
            if (sw == null) {
                return true;
            }
            return sw.getTypedWordValid() || isInSuggestedWords(lower, sw);
        } catch (Exception e) {
            return true;
        }
    }

    private static boolean isInSuggestedWords(final String lower,
            @Nullable final SuggestedWords suggestedWords) {
        if (suggestedWords == null || suggestedWords.isEmpty()) {
            return false;
        }
        // Start at index 1 to skip KIND_TYPED
        for (int i = 1; i < suggestedWords.size(); i++) {
            final String word = suggestedWords.getWord(i);
            if (!TextUtils.isEmpty(word) && lower.equals(word.toLowerCase(Locale.ROOT))) {
                return true;
            }
        }
        return false;
    }

    private static List<String> generateDistractorCandidates(final String correctWord, final String typedWord) {
        final List<String> candidates = new ArrayList<>();
        final Set<String> seenLower = new HashSet<>();
        final String lower = correctWord.toLowerCase(Locale.ROOT);
        final int len = correctWord.length();

        // 1. High-priority sound-preserving spelling substitutions
        final String[][] phoneticPatterns = {
            {"ph", "f"}, {"f", "ph"},
            {"ight", "ite"}, {"ight", "yte"}, {"igh", "ye"},
            {"ough", "uf"}, {"ough", "uff"}, {"ough", "ow"}, {"ough", "oe"},
            {"augh", "af"}, {"augh", "aw"},
            {"tion", "shun"}, {"tion", "sion"}, {"sion", "tion"}, {"sion", "shun"},
            {"ture", "cher"}, {"ture", "chur"},
            {"ie", "ei"}, {"ei", "ie"}, {"ee", "ea"}, {"ea", "ee"}, {"ie", "ee"},
            {"oo", "ew"}, {"oo", "u"}, {"ai", "ay"}, {"ay", "ai"},
            {"oa", "ow"}, {"ow", "oa"}, {"au", "aw"}, {"aw", "au"}, {"oi", "oy"},
            {"ance", "ence"}, {"ence", "ance"},
            {"ant", "ent"}, {"ent", "ant"},
            {"able", "ible"}, {"ible", "able"},
            {"ary", "ery"}, {"ery", "ary"},
            {"dge", "ge"}, {"dge", "je"},
            {"ck", "k"}, {"ck", "c"}, {"qu", "kw"}, {"x", "ks"},
            {"ch", "k"}, {"ch", "sh"}, {"sh", "ch"},
            {"er", "ir"}, {"ir", "er"}, {"ur", "er"}, {"er", "ur"}
        };
        for (final String[] pair : phoneticPatterns) {
            final int idx = lower.indexOf(pair[0]);
            if (idx >= 0) {
                final StringBuilder rep = new StringBuilder();
                for (int k = 0; k < pair[1].length(); k++) {
                    final char srcChar = correctWord.charAt(Math.min(idx + k, len - 1));
                    rep.append(matchCase(srcChar, pair[1].charAt(k)));
                }
                final String mutated = correctWord.substring(0, idx)
                        + rep
                        + correctWord.substring(idx + pair[0].length());
                addDistractorCandidate(candidates, seenLower, mutated, correctWord, typedWord);
            }
        }

        // 2. Leading silent-letter drops/swaps (kn->n, wr->r, gn->n, ps->s, wh->w, rh->r)
        if (len > 3) {
            if (lower.startsWith("kn") || lower.startsWith("gn") || lower.startsWith("pn")) {
                addDistractorCandidate(candidates, seenLower,
                        matchCase(correctWord.charAt(0), correctWord.charAt(1)) + correctWord.substring(2),
                        correctWord, typedWord);
            } else if (lower.startsWith("wr") || lower.startsWith("rh") || lower.startsWith("ps") || lower.startsWith("wh")) {
                final String trimmed = lower.startsWith("wh")
                        ? correctWord.charAt(0) + correctWord.substring(2)
                        : matchCase(correctWord.charAt(0), correctWord.charAt(1)) + correctWord.substring(2);
                addDistractorCandidate(candidates, seenLower, trimmed, correctWord, typedWord);
            }
        }

        // 3. Single-letter phonetic consonant equivalents (soft c<->s, hard c<->k, s<->z)
        for (int i = 0; i < len; i++) {
            final char c = lower.charAt(i);
            final boolean beforeFrontVowel = (i + 1 < len) && "eiy".indexOf(lower.charAt(i + 1)) >= 0;
            if (c == 'c') {
                final char rep = beforeFrontVowel ? 's' : 'k';
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + matchCase(correctWord.charAt(i), rep) + correctWord.substring(i + 1),
                        correctWord, typedWord);
            } else if (c == 'k' && !beforeFrontVowel) {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + matchCase(correctWord.charAt(i), 'c') + correctWord.substring(i + 1),
                        correctWord, typedWord);
            } else if (c == 's' && beforeFrontVowel) {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + matchCase(correctWord.charAt(i), 'c') + correctWord.substring(i + 1),
                        correctWord, typedWord);
            } else if (c == 's' && i > 0 && isVowelChar(lower.charAt(i - 1))) {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + matchCase(correctWord.charAt(i), 'z') + correctWord.substring(i + 1),
                        correctWord, typedWord);
            } else if (c == 'z') {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + matchCase(correctWord.charAt(i), 's') + correctWord.substring(i + 1),
                        correctWord, typedWord);
            }
        }

        // 4. Double/single consonant toggles (sound stays identical in English)
        for (int i = 0; i < len - 1; i++) {
            if (lower.charAt(i) == lower.charAt(i + 1) && !isVowelChar(lower.charAt(i))) {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + correctWord.substring(i + 1),
                        correctWord, typedWord);
            }
        }
        final int dupStart = len > 2 ? 1 : 0;
        for (int i = dupStart; i < len - 1; i++) {
            if (!isVowelChar(lower.charAt(i))) {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i + 1) + correctWord.charAt(i) + correctWord.substring(i + 1),
                        correctWord, typedWord);
            }
        }

        // 5. Unstressed (non-initial) vowel swaps as fallback (e.g., separate -> separete)
        final int vowelStart = len > 4 ? 2 : 1;
        for (int i = vowelStart; i < len; i++) {
            final char c = lower.charAt(i);
            final char[] replacements;
            if (c == 'a') {
                replacements = new char[]{'e', 'o'};
            } else if (c == 'e') {
                replacements = new char[]{'a', 'i'};
            } else if (c == 'i') {
                replacements = new char[]{'e', 'y'};
            } else if (c == 'o') {
                replacements = new char[]{'u', 'a'};
            } else if (c == 'u') {
                replacements = new char[]{'o', 'e'};
            } else {
                continue;
            }
            for (final char rep : replacements) {
                addDistractorCandidate(candidates, seenLower,
                        correctWord.substring(0, i) + matchCase(correctWord.charAt(i), rep) + correctWord.substring(i + 1),
                        correctWord, typedWord);
            }
        }

        // Rank all distractor candidates so the closest-sounding ones are checked first
        final PhoneticProfile typedProfile = buildPhoneticProfile(typedWord);
        final PhoneticProfile targetProfile = buildPhoneticProfile(correctWord);
        final Map<String, Integer> phoneticRankScore = new HashMap<>(candidates.size());
        for (int i = 0; i < candidates.size(); i++) {
            final String cand = candidates.get(i);
            final PhoneticProfile candProfile = buildPhoneticProfile(cand);
            final int consTyped = minPhoneticDistance(typedProfile.consKeys, candProfile.consKeys);
            final int vowTyped = minPhoneticDistance(typedProfile.vowelKeys, candProfile.vowelKeys);
            final int consTarget = minPhoneticDistance(targetProfile.consKeys, candProfile.consKeys);
            final int vowTarget = minPhoneticDistance(targetProfile.vowelKeys, candProfile.vowelKeys);
            // Lower score = sounds closer to both the typed word and the target word
            final int penalty = (consTyped + consTarget) * 10 + (vowTyped + vowTarget) * 4;
            phoneticRankScore.put(cand, penalty);
        }
        Collections.sort(candidates, (a, b) -> Integer.compare(phoneticRankScore.get(a), phoneticRankScore.get(b)));
        return candidates;
    }

    private static String makeGuaranteedInvalidFallback(final String correctWord, final String typedWord) {
        final int mid = correctWord.length() / 2;
        final char ch = correctWord.charAt(mid);
        String fallback = correctWord.substring(0, mid) + ch + ch + correctWord.substring(mid);
        if (fallback.equalsIgnoreCase(typedWord)) {
            fallback = correctWord.substring(0, mid) + ch + ch + ch + correctWord.substring(mid);
        }
        return fallback;
    }

    private static char matchCase(final char original, final char replacement) {
        return Character.isUpperCase(original)
                ? Character.toUpperCase(replacement)
                : Character.toLowerCase(replacement);
    }

    private static void addDistractorCandidate(final List<String> candidates,
            final Set<String> seenLower, final String candidate,
            final String correctWord, final String typedWord) {
        if (!isSinglePlainWord(candidate)) {
            return;
        }
        if (candidate.equalsIgnoreCase(correctWord) || candidate.equalsIgnoreCase(typedWord)) {
            return;
        }
        final String lower = candidate.toLowerCase(Locale.ROOT);
        if (seenLower.add(lower)) {
            candidates.add(candidate);
        }
    }

    private InputTransaction handleSpellingChallengePick(SettingsValues settingsValues,
            SuggestedWordInfo suggestionInfo, CapsMode keyboardCapsMode) {
        Event event = Event.createSuggestionPickedEvent(suggestionInfo);
        InputTransaction inputTransaction = new InputTransaction(settingsValues, event,
                SystemClock.uptimeMillis(), mSpaceState, keyboardCapsMode);

        if (suggestionInfo.getWord().equals(mSpellingTargetWord)) {
            // Correct choice: replace the misspelled word and unlock
            mConnection.beginBatchEdit();
            if (mSpellingWordStart >= 0 && mSpellingWordEnd > mSpellingWordStart) {
                mConnection.setSelection(mSpellingWordStart, mSpellingWordEnd);
                mConnection.commitText(mSpellingTargetWord, 1);
                int afterWord = mSpellingWordStart + mSpellingTargetWord.length() + mSpellingSeparator.length();
                mConnection.setSelection(afterWord, afterWord);
            } else {
                mConnection.deleteTextBeforeCursor(mSpellingTypedWord.length() + mSpellingSeparator.length());
                mConnection.commitText(mSpellingTargetWord + mSpellingSeparator, 1);
            }
            mConnection.endBatchEdit();

            clearSpellingChallenge();
            mSuggestionStripViewAccessor.setNeutralSuggestionStrip();
            inputTransaction.setDidAffectContents();
            inputTransaction.requireShiftUpdate(InputTransaction.SHIFT_UPDATE_NOW);
        }
        // Wrong choice: stay locked so the user must pick again
        return inputTransaction;
    }
}
