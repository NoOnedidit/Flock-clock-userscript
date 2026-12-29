// ==UserScript==
// @name         Flock Clock
// @namespace    https://playstature.com/
// @version      1.13.5
// @description  Flock Clock with subscription-gated organisation and optional war tracking.
// @match        https://playstature.com/*
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_registerMenuCommand
// @connect      playstature.com
// @connect      lamb.playstature.com
// @run-at       document-idle
// @downloadURL  https://update.greasyfork.org/scripts/608705/Flock%20Watch.user.js
// @updateURL    https://update.greasyfork.org/scripts/608705/Flock%20Watch.meta.js
// ==/UserScript==

(function () {
    'use strict';
    if (window.__flockWatchLoaded) return;
    window.__flockWatchLoaded = true;

    const API_PERSONAL = 'https://playstature.com/api/v1/index.php?route=user&selections=timers';
    const API_PROFILE = 'https://playstature.com/api/v1/index.php?route=user&selections=profile';
    const API_ORGANISATION = 'https://playstature.com/api/v1/?route=org&selections=basic,jobs,operations';
    const API_ORGANISATION_BASIC = 'https://playstature.com/api/v1/?route=org&selections=basic';
    const PETS_URL = 'https://playstature.com/pets.php';
    const BACKEND_URL = 'https://lamb.playstature.com/flock';
    const API_ORGANISATION_ACCESS = BACKEND_URL + '/api/organisation/access';
    const API_ORGANISATION_WARS = BACKEND_URL + '/api/organisation/wars';
    const API_REGISTER = BACKEND_URL + '/api/register';
    const API_SUBSCRIPTION = BACKEND_URL + '/api/subscription';
    const API_TRIAL_START = BACKEND_URL + '/api/trial/start';
    const API_HOSPITAL_STATUS = 'https://playstature.com/api/v1/?route=user&selections=status';
    const BACKEND_HOSPITAL_STATUS = BACKEND_URL + '/api/hospital-status';
    const BACKEND_ORGANISATION_OPERATIONS = BACKEND_URL + '/api/organisation-operations';
    const BACKEND_ORGANISATION_VETERINARY_AID = BACKEND_URL + '/api/organisation-veterinary-aid';
    const HOSPITAL_CHECK_INTERVAL = 60000;
    const FREE_ORGANISATION_ID = '13';
    const COMPANION_TRAINING_MS = 3 * 60 * 60 * 1000;

    const ACTIVITY_URLS = {
        chemistry_lab: 'https://playstature.com/index.php?page=businesses&professions=1&prof_tab=chemistry',
        workshop: 'https://playstature.com/workshop.php',
        crafting: 'https://playstature.com/workshop.php',
        apothecary: 'https://playstature.com/lab.php',
        brewing: 'https://playstature.com/lab.php',
        scavenging: 'https://playstature.com/scavenge.php',
        hunting: 'https://playstature.com/hunting.php',
        companion_training: PETS_URL
    };

    const STORE = {
        key: 'flock_watch_api_key',
        session: 'flock_clock_session_token',
        left: 'flock_watch_left',
        top: 'flock_watch_top',
        width: 'flock_watch_width',
        height: 'flock_watch_height',
        minimized: 'flock_watch_minimized',
        tab: 'flock_watch_active_tab',
        background: 'flock_watch_background',
        opacity: 'flock_watch_opacity',
        acknowledged: 'flock_clock_acknowledged',
        launcherLeft: 'flock_clock_launcher_left',
        launcherTop: 'flock_clock_launcher_top',
        personalTracking: 'flock_watch_personal_tracking',
        organisationTracking: 'flock_watch_organisation_tracking',
        activityTracking: 'flock_watch_activity_tracking',
        chemistryBatch: 'flock_watch_chemistry_batch',
        crewJobsReadyAt: 'flock_watch_crew_jobs_ready_at',
        travelAlertPreferences: 'flock_watch_travel_alert_preferences',
        warsTracking: 'flock_watch_wars_tracking'
    };

    const API_INTERVAL = 30000;
    const DISPLAY_INTERVAL = 1000;
    const SUBSCRIPTION_INTERVAL = 300000;

    // All STATURE/backend polling is coordinated across tabs. The elected tab
    // owns the API requests and broadcasts fresh state to the other tabs.
    const TAB_LEASE_KEY = 'flock_watch_polling_leader_v1';
    const TAB_STATE_KEY = 'flock_watch_polling_state_v1';
    const TAB_HEARTBEAT_MS = 4000;
    const TAB_LEASE_MS = 15000;
    const TAB_ID = (Date.now().toString(36) + '-' + Math.random().toString(36).slice(2) + '-' + Math.random().toString(36).slice(2));
    const tabChannel = typeof BroadcastChannel !== 'undefined' ? new BroadcastChannel('flock-watch-shared-polling-v1') : null;
    let pollingLeader = false;
    let backendInitialisedByLeader = false;
    let lastLeaderSyncAt = 0;
    let leaderHeartbeatHandle = null;

    let apiKey = GM_getValue(STORE.key, '');
    let sessionToken = GM_getValue(STORE.session, '');
    const legacyPersonalTracking = GM_getValue(STORE.personalTracking, true) !== false;
    const legacyOrganisationTracking = GM_getValue(STORE.organisationTracking, true) !== false;
    const DEFAULT_ACTIVITY_TRACKING = {
        personal: legacyPersonalTracking,
        crew: legacyPersonalTracking,
        companion: legacyPersonalTracking,
        chemistry: true,
        organisationJobs: legacyOrganisationTracking,
        operations: legacyOrganisationTracking,
        organisationHealth: true
    };
    let activityTracking = { ...DEFAULT_ACTIVITY_TRACKING, ...(GM_getValue(STORE.activityTracking, {}) || {}) };
    const isActivityEnabled = key => activityTracking[key] !== false;
    const hasPersonalActivityEnabled = () => isActivityEnabled('personal') || isActivityEnabled('crew') || isActivityEnabled('companion') || isActivityEnabled('chemistry');
    const hasOrganisationActivityEnabled = () => isActivityEnabled('organisationJobs') || isActivityEnabled('operations');

    let personalTimers = [];
    let personalTravelTimers = [];
    let chemistryBatch = GM_getValue(STORE.chemistryBatch, null);
    let organisationJobs = [];
    let organisationOperations = [];
    let organisationId = null;
    let crewCooldownCapturedOnPage = false;
    let organisationIdentityChecked = false;
    let activeTab = GM_getValue(STORE.tab, 'personal');
    let warsTracking = GM_getValue(STORE.warsTracking, true) !== false;
    let warsData = null;
    let warsAccess = null;

    let syncing = false;
    let registering = false;
    let checkingSubscription = false;
    let checkingHospitalStatus = false;
    let syncingHeistOperations = false;
    let lastOrganisationHealthPollAt = 0;
    let trialStarting = false;
    let subscriptionActive = false;
    let subscriptionInfo = null;
    let subscriptionStatus = 'Not registered';
    let serverOffsetMs = 0;
    let lastError = '';

    let pointerMode = '';
    let pointerStartX = 0, pointerStartY = 0;
    let startLeft = 0, startTop = 0, startWidth = 0, startHeight = 0;
    let settingsOpen = false;
    let acknowledged = GM_getValue(STORE.acknowledged, {});
    if (!acknowledged || typeof acknowledged !== 'object') acknowledged = {};

    let launcher = null, launcherHost = null, launcherRoot = null;
    let launcherDrag = null, launcherDragged = false;
    let completedSnapshot = {};
    const pendingAckCheckTimers = new Set();

    let panel, header, tabs, content, settingsPanel, footer;
    let footerStatus, personalTab, organisationTab, warsTab, minimizeButton;
    let settingsButton, resizeHandle;

    const el = (tag, cls, text) => {
        const node = document.createElement(tag);
        if (cls) node.className = cls;
        if (text !== undefined) node.textContent = text;
        return node;
    };

    function readTabLease() {
        try {
            const raw = localStorage.getItem(TAB_LEASE_KEY);
            return raw ? JSON.parse(raw) : null;
        } catch (_) { return null; }
    }

    function writeTabLease(lease) {
        try { localStorage.setItem(TAB_LEASE_KEY, JSON.stringify(lease)); return true; }
        catch (_) { return false; }
    }

    function makeTabSnapshot() {
        return {
            personalTimers, personalTravelTimers, organisationJobs, organisationOperations,
            organisationId, organisationIdentityChecked, subscriptionActive, subscriptionInfo,
            subscriptionStatus, serverOffsetMs, lastError, chemistryBatch,
            updatedAt: Date.now(), leaderId: TAB_ID
        };
    }

    function broadcastTabSnapshot() {
        if (!pollingLeader) return;
        const snapshot = makeTabSnapshot();
        try { localStorage.setItem(TAB_STATE_KEY, JSON.stringify(snapshot)); } catch (_) {}
        try { tabChannel?.postMessage({ type: 'state', snapshot }); } catch (_) {}
    }

    function applyTabSnapshot(snapshot) {
        if (!snapshot || typeof snapshot !== 'object' || !Number.isFinite(Number(snapshot.updatedAt))) return;
        if (Number(snapshot.updatedAt) < lastLeaderSyncAt) return;
        lastLeaderSyncAt = Number(snapshot.updatedAt);
        personalTimers = Array.isArray(snapshot.personalTimers) ? snapshot.personalTimers : [];
        personalTravelTimers = Array.isArray(snapshot.personalTravelTimers) ? snapshot.personalTravelTimers : [];
        organisationJobs = Array.isArray(snapshot.organisationJobs) ? snapshot.organisationJobs : [];
        organisationOperations = Array.isArray(snapshot.organisationOperations) ? snapshot.organisationOperations : [];
        organisationId = snapshot.organisationId || null;
        organisationIdentityChecked = snapshot.organisationIdentityChecked === true;
        subscriptionActive = snapshot.subscriptionActive === true;
        subscriptionInfo = snapshot.subscriptionInfo || null;
        subscriptionStatus = snapshot.subscriptionStatus || subscriptionStatus;
        serverOffsetMs = Number(snapshot.serverOffsetMs) || 0;
        lastError = snapshot.lastError || '';
        if (snapshot.chemistryBatch) chemistryBatch = snapshot.chemistryBatch;
        if (panel?.classList.contains('fw-open') && !settingsOpen) render();
        updateLauncherFlash();
    }

    function becomePollingFollower() {
        if (!pollingLeader) return;
        pollingLeader = false;
        backendInitialisedByLeader = false;
    }

    async function becomePollingLeader() {
        if (pollingLeader) return;
        pollingLeader = true;
        if (!backendInitialisedByLeader) {
            backendInitialisedByLeader = true;
            if (!sessionToken) await initialiseBackend();
            else { await refreshSubscription(); if (warsTracking) await refreshWars(); }
            if (sessionToken) await checkVeterinaryAidStatus();
        }
        if (pollingLeader) {
            await syncTimers();
            broadcastTabSnapshot();
        }
    }

    function attemptPollingLeadership() {
        let lease = readTabLease();
        const now = Date.now();
        if (lease && lease.id === TAB_ID) {
            writeTabLease({ id: TAB_ID, expiresAt: now + TAB_LEASE_MS });
            if (!pollingLeader) becomePollingLeader();
            return;
        }
        if (lease && Number(lease.expiresAt) > now) {
            becomePollingFollower();
            return;
        }
        // Claim an expired lease and verify the write. A competing tab may win;
        // in that case this tab immediately yields and waits for the next beat.
        writeTabLease({ id: TAB_ID, expiresAt: now + TAB_LEASE_MS });
        lease = readTabLease();
        if (lease?.id === TAB_ID) becomePollingLeader();
        else becomePollingFollower();
    }

    function onSharedTabMessage(message) {
        if (message?.type === 'state' && !pollingLeader) applyTabSnapshot(message.snapshot);
    }

    if (tabChannel) tabChannel.addEventListener('message', event => onSharedTabMessage(event.data));
    window.addEventListener('storage', event => {
        if (event.key === TAB_STATE_KEY && event.newValue && !pollingLeader) {
            try { applyTabSnapshot(JSON.parse(event.newValue)); } catch (_) {}
        }
        if (event.key === TAB_LEASE_KEY) attemptPollingLeadership();
    });
    window.addEventListener('focus', attemptPollingLeadership);
    window.addEventListener('pageshow', attemptPollingLeadership);
    window.addEventListener('pagehide', () => {
        if (pollingLeader) {
            const lease = readTabLease();
            if (lease?.id === TAB_ID) {
                try { localStorage.removeItem(TAB_LEASE_KEY); } catch (_) {}
            }
        }
    });

    function request(url) {
        return new Promise((resolve, reject) => {
            GM_xmlhttpRequest({
                method: 'GET', url,
                headers: { Accept: 'application/json', Authorization: 'Bearer ' + apiKey },
                timeout: 15000,
                onload(response) {
                    let result;
                    try { result = JSON.parse(response.responseText); }
                    catch (_) { reject(new Error('Invalid JSON response (HTTP ' + response.status + ').')); return; }
                    if (response.status < 200 || response.status >= 300 ||
                        result?.ok === false || result?.success === false) {
                        const detail = result?.error || result?.message || ('HTTP ' + response.status);
                        reject(new Error(typeof detail === 'string' ? detail : JSON.stringify(detail)));
                        return;
                    }
                    resolve(result);
                },
                onerror() { reject(new Error('Network error contacting STATURE.')); },
                ontimeout() { reject(new Error('STATURE API request timed out.')); }
            });
        });
    }

    function backendRequest(url, method, body, token) {
        return new Promise((resolve, reject) => {
            const headers = { Accept: 'application/json' };
            if (body !== undefined) headers['Content-Type'] = 'application/json';
            if (token) headers.Authorization = 'Bearer ' + token;
            GM_xmlhttpRequest({
                method, url, headers,
                data: body !== undefined ? JSON.stringify(body) : undefined,
                timeout: 20000,
                onload(response) {
                    let result;
                    try { result = JSON.parse(response.responseText); }
                    catch (_) { reject(new Error('Invalid backend response (HTTP ' + response.status + ').')); return; }
                    if (response.status < 200 || response.status >= 300 ||
                        result?.ok === false || result?.success === false) {
                        const detail = result?.error || result?.message || ('HTTP ' + response.status);
                        const error = new Error(typeof detail === 'string' ? detail : JSON.stringify(detail));
                        error.status = response.status;
                        error.response = result;
                        reject(error);
                        return;
                    }
                    resolve(result);
                },
                onerror() { reject(new Error('Could not contact the Flock Clock server.')); },
                ontimeout() { reject(new Error('Flock Clock server request timed out.')); }
            });
        });
    }

    function askForKey() {
        const entered = prompt('Enter your STATURE API key (used for personal timers and organisation features):', apiKey);
        if (entered === null) return false;
        apiKey = entered.trim();
        GM_setValue(STORE.key, apiKey);
        sessionToken = '';
        GM_setValue(STORE.session, '');
        subscriptionActive = false;
        subscriptionInfo = null;
        subscriptionStatus = 'Registration required';
        organisationIdentityChecked = false;
        return Boolean(apiKey);
    }

    function updateFooterStatus() {
        if (!footerStatus || lastError) return;
        if (!apiKey) footerStatus.textContent = 'API key required';
        else if (!sessionToken) footerStatus.textContent = 'Account not registered';
        else if (!subscriptionActive) footerStatus.textContent = 'Organisation access inactive';
        else footerStatus.textContent = organisationId ? 'Connected · Org ' + organisationId : 'Connected';
    }

    async function registerWithBackend() {
        if (!apiKey || registering) return false;
        registering = true;
        subscriptionStatus = 'Registering account...';
        try {
            const response = await backendRequest(API_REGISTER, 'POST', { apiKey });
            const token = response.token || response.data?.token ||
                response.sessionToken || response.data?.sessionToken;
            if (!token) throw new Error('Registration succeeded but no session token was returned.');
            sessionToken = String(token);
            GM_setValue(STORE.session, sessionToken);
            await refreshSubscription();
            return true;
        } catch (error) {
            subscriptionActive = false;
            subscriptionStatus = 'Registration failed: ' + (error?.message || String(error));
            console.error('[Flock Clock] Registration error:', error);
            return false;
        } finally {
            registering = false;
            updateFooterStatus();
        }
    }

    async function refreshSubscription() {
        if (!sessionToken || checkingSubscription) return false;
        checkingSubscription = true;
        try {
            const response = await backendRequest(API_SUBSCRIPTION, 'GET', undefined, sessionToken);
            subscriptionInfo = response;
            subscriptionActive = response.active === true;
            if (response.organisationId !== undefined && response.organisationId !== null) {
                organisationId = String(response.organisationId);
                organisationIdentityChecked = true;
            }
            if (subscriptionActive) {
                const accessType = String(response.accessType || '').toLowerCase();
                subscriptionStatus = response.temporaryFree === true || accessType === 'temporary_free'
                    ? 'Active · Temporarily free access'
                    : response.permanent === true || accessType === 'free'
                        ? 'Active · Permanent free access'
                        : accessType === 'trial' ? 'Active · Trial' : 'Active · Subscription';
            } else {
                subscriptionStatus = response.message || 'Access inactive';
                organisationJobs = [];
                organisationOperations = [];
            }
            updateFooterStatus();
            if (panel?.classList.contains('fw-open') && !settingsOpen) render();
            return subscriptionActive;
        } catch (error) {
            if (error.status === 401 || error.status === 403) {
                sessionToken = '';
                GM_setValue(STORE.session, '');
                subscriptionActive = false;
                subscriptionStatus = 'Session expired. Re-registering...';
                checkingSubscription = false;
                await registerWithBackend();
                return subscriptionActive;
            }
            subscriptionStatus = 'Subscription check failed: ' + (error?.message || String(error));
            console.error('[Flock Clock] Subscription error:', error);
            updateFooterStatus();
            return false;
        } finally {
            checkingSubscription = false;
        }
    }

    async function initialiseBackend() {
        if (!apiKey) return false;
        return registerWithBackend();
    }

    // Veterinary Aid runs independently of the personal/organisation timer toggles.
    // It uses the same verified API key and authenticated Flock Clock session.
    async function checkVeterinaryAidStatus() {
        if (!pollingLeader || !apiKey || !sessionToken || checkingHospitalStatus) return;
        checkingHospitalStatus = true;
        try {
            const result = await request(API_HOSPITAL_STATUS);
            const status = result?.data?.status?.status;
            const state = String(status?.state || '').toLowerCase();
            if (state !== 'hospital' && state !== 'okay') {
                throw new Error('STATURE did not return a recognised hospital state.');
            }
            const until = state === 'hospital' ? Number(status.until) : null;
            if (state === 'hospital' && (!Number.isSafeInteger(until) || until <= 0)) {
                throw new Error('STATURE returned hospital status without a valid release timestamp.');
            }
            await backendRequest(BACKEND_HOSPITAL_STATUS, 'POST', { state, until }, sessionToken);
        } catch (error) {
            console.warn('[Flock Clock] Veterinary Aid status check failed:', error?.message || error);
        } finally {
            checkingHospitalStatus = false;
        }
    }

    function isPermanentFreeOrganisation() {
        return String(organisationId) === FREE_ORGANISATION_ID ||
            subscriptionInfo?.permanent === true ||
            String(subscriptionInfo?.accessType || '').toLowerCase() === 'free';
    }

    function getTrialRemainingMs() {
        if (!subscriptionInfo?.trialExpiresAt) return 0;
        const expiry = Date.parse(subscriptionInfo.trialExpiresAt);
        return Number.isFinite(expiry) ? Math.max(0, expiry - Date.now()) : 0;
    }

    async function startOrganisationTrial() {
        if (trialStarting || !sessionToken || subscriptionInfo?.temporaryFree === true) return;
        if (isPermanentFreeOrganisation()) { alert('The Flock already has permanent free access.'); return; }
        if (subscriptionInfo?.trialAvailable !== true) {
            alert('This organisation is not currently eligible for a free trial.');
            return;
        }
        if (!confirm('Start the 72-hour Flock Clock free trial for your organisation?\n\nThis trial is shared by every member of your organisation.\nIt can only be started once and cannot be restarted.\n\nThe 72-hour countdown begins immediately after confirmation.')) return;
        trialStarting = true;
        render();
        try {
            await backendRequest(API_TRIAL_START, 'POST', {}, sessionToken);
            await refreshSubscription();
            await syncTimers();
            if (subscriptionInfo?.accessType === 'trial') alert('Your organisation’s 72-hour free trial has started!');
            else if (subscriptionActive) alert('Your organisation already has active access.');
            else alert('The trial request was processed. Please check your organisation access status.');
        } catch (error) {
            console.error('[Flock Clock] Trial activation error:', error);
            await refreshSubscription();
            alert(error?.message || 'The free trial could not be started. Please try again.');
        } finally {
            trialStarting = false;
            render();
        }
    }

    function secondsLeft(obj) {
        if (!obj || typeof obj !== 'object') return null;
        for (const field of ['seconds_left','secondsLeft','time_left','timeLeft',
            'remaining_seconds','remainingSeconds','seconds_remaining','remaining','countdown']) {
            const n = Number(obj[field]);
            if (obj[field] !== undefined && obj[field] !== null && obj[field] !== '' && Number.isFinite(n))
                return Math.max(0, n);
        }
        for (const field of ['ends','ends_at','end_time','endTime','ready_at','readyAt']) {
            const raw = obj[field];
            if (raw === undefined || raw === null || raw === '') continue;
            const n = Number(raw);
            const endMs = Number.isFinite(n) ? (n < 1e12 ? n * 1000 : n) : Date.parse(raw);
            if (Number.isFinite(endMs)) return Math.max(0, (endMs - Date.now()) / 1000);
        }
        return null;
    }

    function formatTime(value) {
        let s = Math.max(0, Math.floor(Number(value) || 0));
        const days = Math.floor(s / 86400);
        const hours = Math.floor((s % 86400) / 3600);
        const minutes = Math.floor((s % 3600) / 60);
        const seconds = s % 60;
        if (days) return days + 'd ' + hours + 'h ' + minutes + 'm';
        if (hours) return hours + 'h ' + minutes + 'm ' + seconds + 's';
        if (minutes) return minutes + 'm ' + seconds + 's';
        return seconds + 's';
    }

    // Compact minute-based duration for the pre-travel warning only.
    function formatTravelMinutes(value) {
        const totalMinutes = Math.max(0, Math.ceil((Number(value) || 0) / 60));
        const days = Math.floor(totalMinutes / 1440);
        const hours = Math.floor((totalMinutes % 1440) / 60);
        const minutes = totalMinutes % 60;
        if (days) return days + 'd' + (hours ? ' ' + hours + 'h' : '') + (minutes ? ' ' + minutes + 'm' : '');
        if (hours) return hours + 'h' + (minutes ? ' ' + minutes + 'm' : '');
        return totalMinutes + 'm';
    }

    function timerRecord(name, activity, seconds, extra, url) {
        const duration = Math.max(0, Number(seconds) || 0);
        return {
            name: name || activity, activity, seconds: Math.ceil(duration),
            endsAt: Date.now() + duration * 1000,
            url: url || ACTIVITY_URLS[activity], extra: extra || ''
        };
    }

    // Crew jobs impose a two-hour lying-low period. crew.php exposes the
    // remaining time in its .ct-person summary; persist the resulting expiry
    // so the clock can keep counting down after the player leaves that page.
    function getCrewJobsCooldownTimer() {
        if (!isActivityEnabled('crew')) return null;
        if (location.pathname.split('/').pop() === 'crew.php' && !crewCooldownCapturedOnPage) {
            crewCooldownCapturedOnPage = true;
            const summary = document.querySelector('.ct-person small')?.textContent || '';
            if (/lying\s+low/i.test(summary)) {
                const match = summary.match(/ready\s+in\s+(.+?)\s*$/i);
                if (match) {
                    const value = match[1];
                    let seconds = 0;
                    const hourMatch = value.match(/(\d+)\s*h(?:ours?)?/i);
                    const minuteMatch = value.match(/(\d+)\s*m(?:in(?:utes?)?)?/i);
                    const secondMatch = value.match(/(\d+)\s*s(?:ec(?:onds?)?)?/i);
                    if (hourMatch || minuteMatch || secondMatch) {
                        seconds = Number(hourMatch?.[1] || 0) * 3600 +
                            Number(minuteMatch?.[1] || 0) * 60 + Number(secondMatch?.[1] || 0);
                    } else {
                        const plainMinutes = value.match(/(\d+)\s*min/i);
                        if (plainMinutes) seconds = Number(plainMinutes[1]) * 60;
                    }
                    if (seconds > 0) {
                        GM_setValue(STORE.crewJobsReadyAt, Date.now() + seconds * 1000);
                        delete acknowledged['personal:crew_jobs'];
                        GM_setValue(STORE.acknowledged, acknowledged);
                    }
                } else if (/lying\s+low.*ready/i.test(summary)) {
                    GM_setValue(STORE.crewJobsReadyAt, 0);
                }
            }
        }
        const readyAt = Number(GM_getValue(STORE.crewJobsReadyAt, 0));
        if (!Number.isFinite(readyAt) || readyAt <= 0) return null;
        const seconds = Math.max(0, Math.ceil((readyAt - Date.now()) / 1000));
        if (seconds <= 0 && acknowledged['personal:crew_jobs']) return null;
        const timer = timerRecord('Crew jobs', 'crew_jobs', seconds, 'Crew jobs · 2-hour lying-low cooldown', 'https://playstature.com/crew.php');
        timer.endsAt = readyAt;
        return timer;
    }

    function getTripName(trip, skill) {
        const site = typeof trip.site === 'string' ? trip.site.trim() : '';
        const pretty = site ? site.replace(/[_-]+/g, ' ').replace(/\b\w/g, c => c.toUpperCase()) : '';
        return pretty ? skill.charAt(0).toUpperCase() + skill.slice(1) + ' — ' + pretty :
            skill.charAt(0).toUpperCase() + skill.slice(1);
    }

    function companionFromResponse(response) {
        const candidates = [
            response?.data?.companion, response?.data?.timers?.companion,
            response?.data?.user?.companion, response?.data?.profile?.companion,
            response?.companion,
            response?.data?.user?.pet, response?.data?.pet
        ];
        return candidates.find(item => item && typeof item === 'object' &&
            (item.trained !== undefined || item.name || item.kind)) || null;
    }

    // The professional Chemistry laboratory exposes its active batch in the
    // page HTML, not in the user:timers API. Capture it while the player visits
    // the Chemistry tab, then persist its ready timestamp for use elsewhere.
    function captureChemistryBatchFromPage() {
        if (!isActivityEnabled('chemistry')) return;
        const page = String(location.href || '');
        const isChemistryPage = /[?&]page=businesses(?:&|$)/.test(page) && /[?&]prof_tab=chemistry(?:&|$)/.test(page);
        if (!isChemistryPage) return;
        const tiles = Array.from(document.querySelectorAll('.spx .tile'));
        const tile = tiles.find(node => /^\s*Active batch\s*[·:]/i.test(node.querySelector('strong')?.textContent || ''));
        if (!tile) {
            chemistryBatch = null;
            GM_setValue(STORE.chemistryBatch, null);
            personalTimers = personalTimers.filter(timer => timer.activity !== 'chemistry_lab');
            personalTravelTimers = personalTravelTimers.filter(timer => timer.activity !== 'chemistry_lab');
            return;
        }
        const heading = String(tile.querySelector('strong')?.textContent || '').replace(/^\s*Active batch\s*[·:]\s*/i, '').trim();
        const small = String(tile.querySelector('small')?.textContent || '');
        const remainingMatch = small.match(/(\d+)\s*minutes?\s*remaining/i);
        const readyMatch = small.match(/ready\s+at\s+(\d{1,2}):(\d{2})\s*UTC/i);
        let readyAt = null;
        if (readyMatch) {
            const now = new Date();
            const today = Date.UTC(now.getUTCFullYear(), now.getUTCMonth(), now.getUTCDate(), Number(readyMatch[1]), Number(readyMatch[2]));
            const candidates = [today - 86400000, today, today + 86400000, today + 172800000]
                .filter(value => value >= Date.now() - 60000);
            if (remainingMatch) {
                const expected = Date.now() + Number(remainingMatch[1]) * 60000;
                readyAt = candidates.sort((a, b) => Math.abs(a - expected) - Math.abs(b - expected))[0] || expected;
            } else readyAt = candidates[0] || today + 86400000;
        } else if (remainingMatch) readyAt = Date.now() + Number(remainingMatch[1]) * 60000;
        if (!heading || !Number.isFinite(readyAt)) return;
        const quantityMatch = heading.match(/\((\d+)\s*[×x]\s*(.+)\)$/i);
        const itemName = quantityMatch ? quantityMatch[2].trim() : heading;
        const quantity = quantityMatch ? Number(quantityMatch[1]) : null;
        chemistryBatch = { heading, itemName, quantity, readyAt, observedAt: Date.now() };
        GM_setValue(STORE.chemistryBatch, chemistryBatch);
    }

    function getChemistryBatchTimer() {
        if (!isActivityEnabled('chemistry') || !chemistryBatch || !Number.isFinite(Number(chemistryBatch.readyAt))) return null;
        const readyAt = Number(chemistryBatch.readyAt);
        const seconds = Math.max(0, Math.ceil((readyAt - Date.now()) / 1000));
        const name = 'Chemistry — ' + String(chemistryBatch.itemName || 'Active batch');
        const readyClock = new Date(readyAt).toISOString().slice(11, 16) + ' UTC';
        const detail = 'Professional laboratory' + (chemistryBatch.quantity ? ' · ' + chemistryBatch.quantity + ' items' : '') + ' · Ready at ' + readyClock;
        const timer = timerRecord(name, 'chemistry_lab', seconds, detail, ACTIVITY_URLS.chemistry_lab);
        timer.endsAt = readyAt;
        return timer;
    }

    function parsePersonalTimers(response, companionResponse = null) {
        const timers = response?.data?.timers || {};
        const production = [], trips = [];
        if (isActivityEnabled('personal')) for (const category of ['crafting', 'brewing']) {
            const entries = Array.isArray(timers[category]) ? timers[category] : [];
            for (const entry of entries) {
                const seconds = secondsLeft(entry);
                if (seconds === null) continue;
                const activity = category === 'crafting' ? 'crafting' : 'brewing';
                const item = String(entry.item || entry.name || entry.item_name || '').trim();
                production.push(timerRecord(item || (activity === 'crafting' ? 'Crafting' : 'Brewing'),
                    activity, seconds, category));
            }
        }
        const tripEntries = Array.isArray(timers.trips) ? timers.trips : [];
        if (isActivityEnabled('personal')) for (const trip of tripEntries) {
            const skill = String(trip.skill || trip.type || trip.activity || '').trim().toLowerCase();
            if (skill !== 'hunting' && skill !== 'scavenging') continue;
            const seconds = secondsLeft(trip);
            if (seconds === null) continue;
            trips.push(timerRecord(getTripName(trip, skill), skill, seconds, trip.site || ''));
        }
        const closest = list => {
            list.sort((a, b) => a.seconds - b.seconds);
            return list.length ? list[0] : null;
        };
        const result = [closest(production), closest(trips)].filter(Boolean);

        // Companion training has a fixed three-hour cooldown. fed/walked are
        // intentionally ignored because those activities are daily.
        const companion = isActivityEnabled('companion') ? (companionFromResponse(companionResponse) || companionFromResponse(response)) : null;
        const trainedRaw = Number(companion?.trained);
        if (Number.isFinite(trainedRaw) && trainedRaw > 0) {
            const trainedAt = trainedRaw < 1e12 ? trainedRaw * 1000 : trainedRaw;
            const readyAt = trainedAt + COMPANION_TRAINING_MS;
            const seconds = Math.max(0, (readyAt - Date.now()) / 1000);
            const companionName = String(companion.name || 'Companion');
            const kind = String(companion.kind || '').replace(/[_-]+/g, ' ')
                .replace(/\b\w/g, c => c.toUpperCase());
            const timer = timerRecord(companionName + ' · ' + (kind || 'Companion'),
                'companion_training', seconds, 'Companion training', PETS_URL);
            timer.endsAt = readyAt;
            timer.companionTrainedAt = trainedAt;
            result.push(timer);
        }
        const crewCooldown = isActivityEnabled('crew') ? getCrewJobsCooldownTimer() : null;
        if (crewCooldown) result.push(crewCooldown);
        const chemistryTimer = getChemistryBatchTimer();
        if (chemistryTimer) result.push(chemistryTimer);
        return result;
    }

    function parsePersonalTravelTimers(response, companionResponse = null) {
        const timers = response?.data?.timers || {};
        const result = [];
        if (isActivityEnabled('personal')) for (const category of ['crafting', 'brewing']) {
            const entries = Array.isArray(timers[category]) ? timers[category] : [];
            for (const entry of entries) {
                const seconds = secondsLeft(entry);
                if (seconds === null) continue;
                const activity = category === 'crafting' ? 'crafting' : 'brewing';
                const item = String(entry.item || entry.name || entry.item_name || '').trim();
                result.push(timerRecord(item || (activity === 'crafting' ? 'Crafting' : 'Brewing'), activity, seconds, category));
            }
        }
        const tripEntries = Array.isArray(timers.trips) ? timers.trips : [];
        if (isActivityEnabled('personal')) for (const trip of tripEntries) {
            const skill = String(trip.skill || trip.type || trip.activity || '').trim().toLowerCase();
            if (skill !== 'hunting' && skill !== 'scavenging') continue;
            const seconds = secondsLeft(trip);
            if (seconds !== null) result.push(timerRecord(getTripName(trip, skill), skill, seconds, trip.site || ''));
        }
        const companion = isActivityEnabled('companion') ? (companionFromResponse(companionResponse) || companionFromResponse(response)) : null;
        const trainedRaw = Number(companion?.trained);
        if (Number.isFinite(trainedRaw) && trainedRaw > 0) {
            const trainedAt = trainedRaw < 1e12 ? trainedRaw * 1000 : trainedRaw;
            const readyAt = trainedAt + COMPANION_TRAINING_MS;
            const seconds = Math.max(0, (readyAt - Date.now()) / 1000);
            const companionName = String(companion.name || 'Companion');
            const kind = String(companion.kind || '').replace(/[_-]+/g, ' ').replace(/\b\w/g, c => c.toUpperCase());
            const timer = timerRecord(companionName + ' · ' + (kind || 'Companion'), 'companion_training', seconds, 'Companion training', PETS_URL);
            timer.endsAt = readyAt;
            timer.companionTrainedAt = trainedAt;
            result.push(timer);
        }
        const crewCooldown = isActivityEnabled('crew') ? getCrewJobsCooldownTimer() : null;
        if (crewCooldown) result.push(crewCooldown);
        const chemistryTimer = getChemistryBatchTimer();
        if (chemistryTimer) result.push(chemistryTimer);
        return result;
    }

    function findJobArray(response) {
        const candidates = [response?.data?.jobs?.jobs, response?.data?.jobs?.items,
            response?.data?.jobs, response?.jobs?.jobs, response?.jobs];
        for (const candidate of candidates) if (Array.isArray(candidate)) return candidate;
        return [];
    }

    function extractOrganisationId(response) {
        const d = response?.data || {};
        const containers = [d.basic,d.org,d.organisation,d.organization,d.faction,
            d.basic?.org,d.basic?.organisation,d.basic?.organization,d.jobs?.basic,
            response?.basic,response?.org,response?.organisation,response?.organization,response?.faction];
        for (const obj of containers) {
            if (!obj || typeof obj !== 'object') continue;
            const value = obj.id ?? obj.organisation_id ?? obj.organization_id ?? obj.org_id ??
                obj.faction_id ?? obj.organisationId ?? obj.organizationId ?? obj.orgId ?? obj.factionId;
            if (value !== undefined && value !== null && /^\d+$/.test(String(value))) return String(value);
        }
        try {
            const url = new URL(location.href);
            if (url.searchParams.get('page') === 'factions' && url.searchParams.get('id'))
                return url.searchParams.get('id');
        } catch (_) {}
        return null;
    }

    async function reportOrganisationReadiness(response) {
        if (!sessionToken || !subscriptionActive || !hasOrganisationActivityEnabled() || syncingHeistOperations) return;
        const heistItems = isActivityEnabled('organisationJobs') ? findJobArray(response).map(job => {
            const seconds = job.seconds_left !== undefined && job.seconds_left !== null
                ? Number(job.seconds_left) : null;
            const readyAt = Number(job.ready_at);
            const readyAtPassed = Number.isFinite(readyAt) && readyAt > 0 &&
                readyAt * 1000 <= Date.now() + serverOffsetMs;
            return {
                key: String(job.key || job.name || '').slice(0, 80),
                name: String(job.name || job.title || job.key || 'Heist').slice(0, 100),
                ready: job.ready === true || (Number.isFinite(seconds) && seconds <= 0) || readyAtPassed,
                readyAt: Number.isFinite(readyAt) && readyAt > 0 ? readyAt : null
            };
        }) : [];
        const operationItems = isActivityEnabled('operations') ? organisationOperations.map(op => ({
            key: String(op.key || op.name || '').slice(0, 80),
            name: String(op.name || op.key || 'Operation').slice(0, 100),
            ready: op.ready === true,
            readyAt: op.readyAt || null
        })) : [];
        if (!heistItems.length && !operationItems.length) return;
        syncingHeistOperations = true;
        try {
            await backendRequest(BACKEND_ORGANISATION_OPERATIONS, 'POST', {
                heists: heistItems,
                operations: operationItems
            }, sessionToken);
        } catch (error) {
            console.error('[Flock Clock] Organisation readiness sync failed:', error);
        } finally {
            syncingHeistOperations = false;
        }
    }

    async function reportOrganisationHealth(response) {
        if (!sessionToken || !subscriptionActive || !isActivityEnabled('organisationHealth')) return;
        const basic = response?.data?.basic || response?.basic || {};
        const rawMembers = Array.isArray(basic.members) ? basic.members : [];
        if (!rawMembers.length) return;
        const orgId = extractOrganisationId(response) || organisationId;
        if (!orgId) return;
        const orgName = String(basic.name || basic.organisation_name || basic.organization_name || basic.org_name || ('Organisation ' + orgId)).slice(0, 100);
        const members = rawMembers.map(member => {
            const playerId = member?.id ?? member?.player_id ?? member?.playerId ?? member?.user_id;
            const playerName = member?.name ?? member?.player_name ?? member?.playerName ?? '';
            const state = String(member?.status ?? member?.state ?? '').trim().toLowerCase();
            return { playerId: String(playerId ?? ''), playerName: String(playerName).slice(0, 80), state };
        }).filter(member => /^\d{1,20}$/.test(member.playerId) && (member.state === 'hospital' || member.state === 'okay'));
        if (!members.length) return;
        try {
            await backendRequest(BACKEND_ORGANISATION_VETERINARY_AID, 'POST', { orgId, orgName, members }, sessionToken);
        } catch (error) {
            console.warn('[Flock Clock] Organisation Health sync failed:', error);
        }
    }

    function parseOrganisationJobs(response) {
        return findJobArray(response).map((job, index) => {
            const seconds = secondsLeft(job);
            const name = String(job.name || job.title || job.tender_name || job.job_name ||
                job.contract_name || job.tender || job.key || ('Organisation job ' + (index + 1)));
            const status = String(job.status || job.state || '').toLowerCase();
            const completed = job.ready === true || job.completed === true ||
                status.includes('complete') || status.includes('finished') || status === 'ready' ||
                (seconds !== null && seconds <= 0);
            return { name, seconds: seconds === null ? null : Math.ceil(seconds),
                endsAt: seconds === null ? null : Date.now() + seconds * 1000,
                completed, status: status || (completed ? 'Ready' : 'Organisation job') };
        });
    }

    function parseOrganisationOperations(response) {
        const data = response?.data?.operations;
        if (!data || typeof data !== 'object') return [];
        if (Number.isFinite(Number(data.server_time)))
            serverOffsetMs = Number(data.server_time) * 1000 - Date.now();
        const entries = Array.isArray(data.operations) ? data.operations : [];
        return entries.map(operation => {
            const key = String(operation.key || operation.name || 'unknown');
            const readyAt = Number(operation.ready_at);
            let seconds = null;
            if (Number.isFinite(readyAt) && readyAt > 0)
                seconds = Math.max(0, (readyAt * 1000 - (Date.now() + serverOffsetMs)) / 1000);
            const ready = operation.ready === true || (seconds !== null && seconds <= 0);
            return { key, name: String(operation.name || key), cost: operation.cost,
                reward: operation.reward, readyAt: Number.isFinite(readyAt) && readyAt > 0 ? readyAt : null,
                endsAt: seconds === null ? null : Date.now() + seconds * 1000,
                seconds: ready ? 0 : seconds === null ? null : Math.ceil(seconds), ready };
        });
    }

    function updateOperationCountdowns() {
        organisationOperations.forEach(op => {
            if (op.ready) { op.seconds = 0; return; }
            if (op.readyAt !== null) {
                op.seconds = Math.max(0, Math.ceil((op.readyAt * 1000 - (Date.now() + serverOffsetMs)) / 1000));
                if (op.seconds <= 0) op.ready = true;
            } else if (Number.isFinite(op.endsAt)) {
                op.seconds = Math.max(0, Math.ceil((op.endsAt - Date.now()) / 1000));
                if (op.seconds <= 0) op.ready = true;
            }
        });
    }

    const operationAckKey = op => 'org:operation:' + op.key;
    function heistsUrl() {
        return organisationId ? 'https://playstature.com/index.php?page=factions&id=' +
            encodeURIComponent(organisationId) + '&section=heists' : null;
    }

    const style = document.createElement('style');
    style.textContent = `
      #flock-watch{--fw-bg:#171d19;--fw-panel:#222b24;--fw-line:#465849;--fw-muted:#d0dacb;--fw-text:#f0f5ed;--fw-green:#b6e0ad;position:fixed;z-index:999999;top:80px;left:20px;width:420px;height:560px;min-width:310px;min-height:300px;max-width:calc(100vw - 12px);max-height:calc(100vh - 12px);background:radial-gradient(ellipse at 12% 0%,#304432 0,transparent 40%),linear-gradient(180deg,#171d19 0,#202a22 100%);color:var(--fw-text);border:1px solid var(--fw-line);border-radius:18px;box-shadow:0 12px 30px #080d0980;font:13px/1.5 system-ui,-apple-system,Segoe UI,sans-serif;display:none;flex-direction:column;overflow:hidden;box-sizing:border-box}
      #flock-watch *{box-sizing:border-box}#flock-watch.fw-open{display:flex}
      #flock-watch .fw-header{display:flex;align-items:center;justify-content:space-between;padding:12px 14px;background:rgba(34,43,36,.96);border-bottom:1px solid #465849;cursor:move;user-select:none;flex:0 0 auto}
      #flock-watch .fw-brand{display:flex;flex-direction:column;gap:1px}#flock-watch .fw-eyebrow{font-size:9px;font-weight:850;letter-spacing:.13em;color:#c5e5b9}#flock-watch .fw-title{font-size:17px;font-weight:850;letter-spacing:-.035em;color:#f5f8f2;line-height:1.2}#flock-watch .fw-header-buttons{display:flex;gap:7px}
      #flock-watch button{border:1px solid #607363;border-radius:10px;padding:8px 11px;color:#f0f5ed;font:inherit;font-size:12px;background:#303d32;cursor:pointer;font-weight:700;transition:background .15s,border-color .15s,transform .15s}
      #flock-watch button:hover{background:#3a4b3b;border-color:#789477}#flock-watch button:active{transform:translateY(1px)}#flock-watch button:disabled{opacity:.55;cursor:wait}
      #flock-watch .fw-tabs{display:flex;gap:7px;padding:11px 12px 0;flex:0 0 auto;border-bottom:1px solid #465849}
      #flock-watch .fw-tab{flex:1;background:transparent;border-color:transparent;color:#d0dacb;padding:9px 10px;border-radius:10px 10px 0 0}
      #flock-watch .fw-tab.active{background:#354a36;border-color:#789477;color:#f0f8ec}
      #flock-watch .fw-content{flex:1;min-height:0;padding:12px;overflow:auto;scrollbar-color:#607363 #19221b}
      #flock-watch .fw-card{display:grid;grid-template-columns:minmax(0,1fr) auto;grid-template-areas:"name time" "detail detail";align-items:center;column-gap:10px;row-gap:3px;border:1px solid var(--fw-line);border-radius:13px;padding:11px 13px;margin-bottom:8px;background:linear-gradient(145deg,#29352b,#202a22);box-shadow:0 5px 14px #080d0930}
      #flock-watch .fw-card-title{grid-area:name;min-width:0;font-size:13px;font-weight:750;line-height:1.3;margin:0;color:#f0f5ed;overflow-wrap:anywhere}
      #flock-watch .fw-time{grid-area:time;font-size:15px;line-height:1.2;font-weight:800;text-align:right;white-space:nowrap;color:#c1e6b8}
      #flock-watch .fw-subtitle{grid-area:detail;font-size:11px;color:#d0dacb;margin:0;line-height:1.4}
      #flock-watch .fw-section-title{font-size:11px;font-weight:800;color:#c5e5b9;margin:12px 2px 7px;text-transform:uppercase;letter-spacing:.11em}
      #flock-watch .fw-empty{padding:20px 12px;text-align:center;color:#d0dacb;font-size:13px;line-height:1.55;border:1px dashed #607363;border-radius:12px;background:#19221b80}
      #flock-watch .fw-error{white-space:pre-wrap;overflow-wrap:anywhere;background:#422b28;border:1px solid #a56a5e;border-radius:10px;padding:10px;color:#ffcbc1;font-size:12px}
      #flock-watch .fw-footer{padding:8px 12px;background:#19221b;color:#d0dacb;border-top:1px solid #465849;font-size:10px;display:flex;justify-content:space-between;gap:8px;flex:0 0 auto}
      #flock-watch .fw-personal-alert{border-color:#55a66a;background:#203b29;cursor:pointer;animation:fwPersonalPulse .65s infinite alternate}
      #flock-watch .fw-organisation-alert{border-color:#4b9dff;background:#1e344b;cursor:pointer;animation:fwOrganisationPulse .65s infinite alternate}
      #flock-watch .fw-summary{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:9px 11px;margin:0 0 10px;border:1px solid var(--fw-line);border-radius:11px;background:rgba(34,43,36,.88)}
      #flock-watch .fw-summary-label{font-size:11px;color:var(--fw-muted);font-weight:700}#flock-watch .fw-summary-value{font-size:12px;color:var(--fw-green);font-weight:850}
      #flock-watch .fw-metric-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:8px;margin:8px 0}
      #flock-watch .fw-metric-card{min-width:0;padding:10px 12px;border:1px solid var(--fw-line);border-radius:12px;background:linear-gradient(145deg,#29352b,#202a22)}
      #flock-watch .fw-metric-label{font-size:10px;color:var(--fw-muted);text-transform:uppercase;letter-spacing:.07em;font-weight:800;overflow-wrap:anywhere}
      #flock-watch .fw-metric-value{font-size:17px;color:#c1e6b8;font-weight:850;margin-top:3px;overflow-wrap:anywhere}
      #flock-watch .fw-return-alert{border-color:#e34c58;background:#482b30;cursor:pointer;animation:fwReturnPulse .5s infinite alternate}
      #flock-watch .fw-trial-card{border:1px solid #789477;background:linear-gradient(145deg,#293b2c,#202a22);border-radius:12px;padding:12px;margin-bottom:9px}
      #flock-watch .fw-trial-heading{font-size:13px;font-weight:800;margin-bottom:4px;color:#f1f7ed}
      #flock-watch .fw-trial-time{font-size:17px;font-weight:800;margin:5px 0;color:#c1e6b8}
      #flock-watch .fw-trial-button{width:100%;margin-top:8px;padding:9px 12px;background:#628d65;border-color:#8bb68b;color:white}
      #flock-watch .fw-trial-button:hover{background:#79a77b}
      @keyframes fwPersonalPulse{from{background:#203b29;box-shadow:0 0 2px #55a66a}to{background:#285b37;box-shadow:0 0 12px #55c878}}
      @keyframes fwOrganisationPulse{from{background:#1e344b;box-shadow:0 0 2px #4b9dff}to{background:#20558a;box-shadow:0 0 12px #4b9dff}}
      @keyframes fwReturnPulse{from{background:#482b30;box-shadow:0 0 2px #e34c58}to{background:#8c2732;box-shadow:0 0 12px #f34}}
      #flock-watch .fw-hidden{display:none!important}#flock-watch .fw-settings{padding:12px;overflow:auto;flex:1;min-height:0;scrollbar-color:#607363 #19221b}
      #flock-watch .fw-settings-group{border:1px solid #465849;border-radius:14px;padding:12px;margin:0 0 10px;background:rgba(34,43,36,.88)}
      #flock-watch .fw-settings-group-title{font-size:13px;font-weight:800;margin-bottom:6px;color:#f1f7ed}
      #flock-watch .fw-setting-row{display:flex;align-items:center;justify-content:space-between;gap:12px;margin:10px 0}
      #flock-watch .fw-setting-copy{flex:1;min-width:0}
      #flock-watch .fw-setting-label{font-size:12px;font-weight:700;color:#f0f5ed}
      #flock-watch .fw-setting-row .fw-setting-note{margin-top:3px;font-size:10px}
      #flock-watch input,#flock-watch select{max-width:100%;background:#19221b;color:#f0f5ed;border:1px solid #607363;border-radius:10px;padding:8px 10px;font:inherit}
      #flock-watch input:focus,#flock-watch select:focus{outline:2px solid #a6d5a055;border-color:#b6e0ad}
      #flock-watch input[type=color]{width:48px;height:32px;padding:3px;border:1px solid #607363;border-radius:9px;background:#19221b}
      #flock-watch input[type=range]{width:130px;accent-color:#b6e0ad}
      #flock-watch input[type=checkbox]{width:19px;height:19px;accent-color:#8bb68b;cursor:pointer}
      #flock-watch .fw-setting-actions{display:flex;gap:8px;flex-wrap:wrap;margin-top:14px}
      #flock-watch .fw-setting-note{font-size:11px;color:#d0dacb;line-height:1.45}
      #flock-watch .fw-access-status{border:1px solid #465849;border-radius:12px;padding:10px 12px;margin:9px 0;font-size:11px;line-height:1.5;overflow-wrap:anywhere;background:#19221b}
      #flock-watch .fw-resize{position:absolute;right:0;bottom:0;width:22px;height:22px;cursor:nwse-resize;touch-action:none;background:linear-gradient(135deg,transparent 50%,#789477 51%,#789477 58%,transparent 59%,transparent 68%,#789477 69%,#789477 76%,transparent 77%)}
      @media(max-width:480px){#flock-watch{width:calc(100vw - 12px)!important;left:6px!important;max-height:calc(100vh - 12px)}#flock-watch .fw-content,#flock-watch .fw-settings{padding:9px}}
    `;

    document.head.appendChild(style);

    panel = el('div'); panel.id = 'flock-watch';
    panel.style.left = GM_getValue(STORE.left, 20) + 'px';
    panel.style.top = GM_getValue(STORE.top, 80) + 'px';
    panel.style.width = GM_getValue(STORE.width, 420) + 'px';
    panel.style.height = GM_getValue(STORE.height, 560) + 'px';

    header = el('div', 'fw-header');
    const brand = el('div', 'fw-brand');
    brand.append(el('div', 'fw-eyebrow', 'FLOCK CLOCK · THE FLOCKHOUSE'));
    brand.append(el('div', 'fw-title', 'Flock Clock'));
    header.appendChild(brand);
    const headerButtons = el('div', 'fw-header-buttons');
    settingsButton = el('button', '', '⚙');
    minimizeButton = el('button', '', '−');
    headerButtons.append(settingsButton, minimizeButton);
    header.appendChild(headerButtons);

    tabs = el('div', 'fw-tabs');
    personalTab = el('button', 'fw-tab', 'Personal');
    organisationTab = el('button', 'fw-tab', 'Organisation');
    warsTab = el('button', 'fw-tab', 'Wars');
    tabs.append(personalTab, organisationTab, warsTab);
    content = el('div', 'fw-content');
    settingsPanel = el('div', 'fw-settings fw-hidden');
    footer = el('div', 'fw-footer');
    footerStatus = el('span', '', 'Connecting...');
    footer.append(footerStatus, el('span', '', 'Auto · 30s'));
    resizeHandle = el('div', 'fw-resize');
    panel.append(header, tabs, content, settingsPanel, footer, resizeHandle);
    document.body.appendChild(panel);

    function getWarReturnAlerts() {
        const events = Array.isArray(warsData?.enemyStatusHistory) ? warsData.enemyStatusHistory :
            Array.isArray(warsData?.data?.enemyStatusHistory) ? warsData.data.enemyStatusHistory : [];
        const byPlayer = new Map();
        events.forEach(event => {
            const playerId = String(event?.playerId || '').trim();
            if (!/^\\d{1,20}$/.test(playerId)) return;
            if (!byPlayer.has(playerId)) byPlayer.set(playerId, []);
            byPlayer.get(playerId).push(event);
        });
        const alerts = [];
        byPlayer.forEach((playerEvents, playerId) => {
            playerEvents.sort((a, b) => new Date(a.observedAt || 0).getTime() - new Date(b.observedAt || 0).getTime());
            let wasAbroad = false;
            playerEvents.forEach(event => {
                const whereabouts = event?.whereabouts || {};
                const isAbroad = Boolean(whereabouts.abroad) || String(whereabouts.status || '').toLowerCase() === 'abroad';
                const isOkay = !whereabouts.abroad && String(whereabouts.status || '').toLowerCase() === 'okay';
                if (wasAbroad && isOkay) {
                    const observedAt = event.observedAt || '';
                    alerts.push({
                        key: 'war-return:' + playerId + ':' + String(observedAt),
                        playerId,
                        playerName: String(event.playerName || 'Enemy member'),
                        observedAt
                    });
                }
                wasAbroad = isAbroad;
            });
        });
        return alerts.sort((a, b) => new Date(b.observedAt || 0).getTime() - new Date(a.observedAt || 0).getTime());
    }

    function hasUnacknowledgedCompletion() {
        const all = [
            ...personalTimers.map(t => ({ key: 'personal:' + t.activity, done: t.seconds <= 0 })),
            ...organisationJobs.map(j => ({ key: 'org:' + j.name, done: j.completed || (j.seconds !== null && j.seconds <= 0) })),
            ...organisationOperations.map(o => ({ key: operationAckKey(o), done: o.ready }))
        ];
        all.forEach(item => {
            if (item.done && !acknowledged[item.key]) completedSnapshot[item.key] = true;
            if (!item.done) delete completedSnapshot[item.key];
        });
        getWarReturnAlerts().forEach(alert => {
            if (!acknowledged[alert.key]) completedSnapshot[alert.key] = true;
        });
        return Object.keys(completedSnapshot).some(key => !acknowledged[key]);
    }

    function updateLauncherFlash() {
        if (!launcher) return;
        hasUnacknowledgedCompletion();
        const pending = Object.keys(completedSnapshot).filter(key => !acknowledged[key]);
        const type = pending.some(key => key.startsWith('war-return:')) ? 'return' :
            pending.some(key => key.startsWith('org:')) ? 'organisation' :
            pending.some(key => key.startsWith('personal:')) ? 'personal' : '';
        launcher.classList.remove('fw-launch-flash', 'fw-launch-flash-personal', 'fw-launch-flash-organisation', 'fw-launch-flash-return');
        if (type) launcher.classList.add('fw-launch-flash', 'fw-launch-flash-' + type);
    }

    function positionPanel() {
        if (!launcher) return;
        const r = launcher.getBoundingClientRect();
        const width = Math.min(420, window.innerWidth - 16);
        panel.style.width = width + 'px';
        panel.style.left = Math.max(8, Math.min(window.innerWidth - width - 8, r.right - width)) + 'px';
        panel.style.top = Math.min(window.innerHeight - 80, r.bottom + 7) + 'px';
        panel.style.height = Math.min(Number(GM_getValue(STORE.height, 430)),
            Math.max(240, window.innerHeight - r.bottom - 20)) + 'px';
    }

    function openClock() {
        positionPanel();
        panel.classList.add('fw-open');
        tabs.classList.remove('fw-hidden');
        content.classList.remove('fw-hidden');
        minimizeButton.textContent = '−';
        GM_setValue(STORE.minimized, false);
        if (settingsOpen) settingsPanel.classList.remove('fw-hidden');
        else render();
    }

    function closeClock() {
        panel.classList.remove('fw-open');
        GM_setValue(STORE.minimized, true);
    }

    function mountLauncher() {
        if (!launcherHost) {
            launcherHost = document.createElement('div');
            launcherHost.id = 'flock-clock-launcher-host';
            launcherHost.style.cssText = 'position:fixed;top:calc(env(safe-area-inset-top,0px) + 10px);right:10px;z-index:2147483647;display:block;visibility:visible;opacity:1;pointer-events:auto;contain:layout style;isolation:isolate';
            launcherRoot = launcherHost.attachShadow({ mode: 'open' });
            const s = document.createElement('style');
            s.textContent = `:host{all:initial}button{display:inline-flex;align-items:center;justify-content:center;min-height:38px;padding:8px 12px;margin:0;border:1px solid #789477;border-radius:20px;background:#222b24;color:#f3f6fa;box-shadow:0 2px 10px #0007;font:700 13px Arial,sans-serif;white-space:nowrap;cursor:pointer;touch-action:none}button.fw-launch-flash{animation:fwLauncherPulse .5s infinite alternate}@keyframes fwLauncherPulse{from{background:var(--fw-flash-from,#263b31);box-shadow:0 0 2px var(--fw-flash-glow,#35d07f)}to{background:var(--fw-flash-to,#17643b);box-shadow:0 0 12px var(--fw-flash-glow,#35d07f)}}button.fw-launch-flash-personal{--fw-flash-from:#263b31;--fw-flash-to:#17643b;--fw-flash-glow:#35d07f}button.fw-launch-flash-organisation{--fw-flash-from:#26364b;--fw-flash-to:#174f86;--fw-flash-glow:#4b9dff}button.fw-launch-flash-return{--fw-flash-from:#482b30;--fw-flash-to:#a32232;--fw-flash-glow:#ff5968}`;
            launcher = document.createElement('button');
            launcher.type = 'button'; launcher.textContent = '🐑 Flock Clock';
            launcher.setAttribute('aria-label', 'Drag to move; tap to open Flock Clock timers');
            launcher.addEventListener('pointerdown', event => {
                if (event.button !== undefined && event.button !== 0) return;
                const r = launcherHost.getBoundingClientRect();
                launcherDrag = { pointerId:event.pointerId, startX:event.clientX, startY:event.clientY,
                    left:r.left, top:r.top, moved:false };
                launcherDragged = false;
                try { launcher.setPointerCapture(event.pointerId); } catch (_) {}
                event.preventDefault();
            });
            launcher.addEventListener('pointermove', event => {
                if (!launcherDrag || event.pointerId !== launcherDrag.pointerId) return;
                const dx = event.clientX - launcherDrag.startX, dy = event.clientY - launcherDrag.startY;
                if (!launcherDrag.moved && Math.hypot(dx, dy) < 6) return;
                launcherDrag.moved = true; launcherDragged = true;
                launcherHost.style.left = Math.max(0, Math.min(innerWidth - launcherHost.offsetWidth, launcherDrag.left + dx)) + 'px';
                launcherHost.style.top = Math.max(0, Math.min(innerHeight - launcherHost.offsetHeight, launcherDrag.top + dy)) + 'px';
                launcherHost.style.right = 'auto';
            });
            const finishDrag = event => {
                if (!launcherDrag || (event && event.pointerId !== launcherDrag.pointerId)) return;
                if (launcherDrag.moved) {
                    const r = launcherHost.getBoundingClientRect();
                    GM_setValue(STORE.launcherLeft, Math.round(r.left));
                    GM_setValue(STORE.launcherTop, Math.round(r.top));
                    setTimeout(() => { launcherDragged = false; }, 250);
                }
                launcherDrag = null;
            };
            launcher.addEventListener('pointerup', finishDrag);
            launcher.addEventListener('pointercancel', finishDrag);
            launcher.addEventListener('click', event => {
                if (launcherDragged) { event.preventDefault(); event.stopPropagation(); return; }
                panel.classList.contains('fw-open') ? closeClock() : openClock();
            });
            launcherRoot.append(s, launcher);
            const left = GM_getValue(STORE.launcherLeft, null), top = GM_getValue(STORE.launcherTop, null);
            if (left !== null && top !== null) {
                launcherHost.style.left = Math.max(0, Math.min(innerWidth - 80, Number(left))) + 'px';
                launcherHost.style.top = Math.max(0, Math.min(innerHeight - 48, Number(top))) + 'px';
                launcherHost.style.right = 'auto';
            }
        }
        if (!launcherHost.isConnected) (document.documentElement || document.body).appendChild(launcherHost);
        updateLauncherFlash();
    }

    const launcherObserver = new MutationObserver(mountLauncher);
    launcherObserver.observe(document.documentElement, { childList:true, subtree:true });
    mountLauncher();

    window.addEventListener('resize', () => {
        if (launcherHost && launcherHost.style.left !== '') {
            const r = launcherHost.getBoundingClientRect();
            launcherHost.style.left = Math.max(0, Math.min(innerWidth - launcherHost.offsetWidth, r.left)) + 'px';
            launcherHost.style.top = Math.max(0, Math.min(innerHeight - launcherHost.offsetHeight, r.top)) + 'px';
            GM_setValue(STORE.launcherLeft, parseInt(launcherHost.style.left, 10));
            GM_setValue(STORE.launcherTop, parseInt(launcherHost.style.top, 10));
        }
        if (panel.classList.contains('fw-open')) positionPanel();
    });

    document.addEventListener('click', event => {
        if (panel.classList.contains('fw-open') && !panel.contains(event.target) &&
            event.target !== launcherHost && !(launcherHost && launcherHost.contains(event.target))) closeClock();
    });

    function showError(message) {
        lastError = message;
        footerStatus.textContent = 'API error';
        content.replaceChildren(el('div', 'fw-error', message));
    }

    function renderPersonal() {
        content.replaceChildren();
        if (!hasPersonalActivityEnabled()) {
            content.append(el('div', 'fw-empty', 'Personal activities are turned off. Enable the activities you want in Settings.'));
            return;
        }
        if (!personalTimers.length) {
            content.append(el('div', 'fw-empty', 'No active personal timers found.'));
            return;
        }
        const readyCount = personalTimers.filter(timer => timer.seconds <= 0).length;
        const summary = el('div', 'fw-summary');
        summary.append(el('span', 'fw-summary-label', personalTimers.length + ' active timer' + (personalTimers.length === 1 ? '' : 's')));
        summary.append(el('span', 'fw-summary-value', readyCount + ' ready'));
        content.append(summary);
        content.append(el('div', 'fw-section-title', 'Personal activity'));
        personalTimers.forEach(timer => {
            const card = el('div', 'fw-card');
            card.append(el('div', 'fw-card-title', timer.name));
            card.append(el('div', 'fw-time', timer.seconds <= 0 ? 'READY' : formatTime(timer.seconds)));
            card.append(el('div', 'fw-subtitle',
                timer.activity === 'companion_training' ? '🐾 Companion training · 3-hour cooldown' :
                timer.activity === 'chemistry_lab' ? timer.extra :
                timer.activity === 'crew_jobs' ? 'Crew jobs · 2-hour lying-low cooldown' :
                timer.activity.charAt(0).toUpperCase() + timer.activity.slice(1)));
            const key = 'personal:' + timer.activity;
            if (timer.seconds <= 0 && !acknowledged[key]) {
                card.classList.add('fw-personal-alert');
                card.addEventListener('click', () => {
                    acknowledged[key] = { at:Date.now(), kind:'personal', activity:timer.activity,
                        companionTrainedAt:timer.companionTrainedAt || null };
                    GM_setValue(STORE.acknowledged, acknowledged);
                    updateLauncherFlash();
                    if (timer.url) location.href = timer.url;
                    scheduleAcknowledgedCheck(key);
                });
            }
            content.appendChild(card);
        });
    }

    function renderOrganisationTrial() {
        if (subscriptionInfo?.temporaryFree === true || isPermanentFreeOrganisation()) return;
        const type = String(subscriptionInfo?.accessType || '').toLowerCase();
        if (type === 'trial' && subscriptionInfo?.trialExpiresAt) {
            const remaining = getTrialRemainingMs();
            const card = el('div', 'fw-trial-card');
            card.append(el('div', 'fw-trial-heading', 'Organisation free trial'));
            card.append(el('div', 'fw-subtitle', 'Your organisation-wide 72-hour trial is active.'));
            card.append(el('div', 'fw-trial-time', remaining > 0 ? formatTime(Math.ceil(remaining / 1000)) : 'TRIAL EXPIRED'));
            card.append(el('div', 'fw-subtitle', 'All members of your organisation share this trial.'));
            content.appendChild(card);
            return;
        }
        if (subscriptionInfo?.trialAvailable === true) {
            const card = el('div', 'fw-trial-card');
            card.append(el('div', 'fw-trial-heading', '72-hour free trial'));
            card.append(el('div', 'fw-subtitle', 'Start a free 72-hour trial for your entire organisation. It can only be started once.'));
            const button = el('button', 'fw-trial-button', trialStarting ? 'Starting trial...' : 'Start Free Trial');
            button.disabled = trialStarting;
            button.addEventListener('click', startOrganisationTrial);
            card.appendChild(button); content.appendChild(card); return;
        }
        if (subscriptionInfo?.trialUsed === true) {
            const card = el('div', 'fw-trial-card');
            card.append(el('div', 'fw-trial-heading', 'Free trial already used'));
            card.append(el('div', 'fw-subtitle', 'This organisation has already used its one-time 72-hour free trial.'));
            content.appendChild(card);
        }
    }

    function renderOrganisation() {
        content.replaceChildren();
        renderOrganisationTrial();
        if (!hasOrganisationActivityEnabled()) {
            content.append(el('div', 'fw-empty', 'Organisation activities are turned off. Enable jobs or operations in Settings.'));
            return;
        }
        if (!subscriptionActive) {
            content.append(el('div', 'fw-empty', 'Organisation features require an active Flock Clock account.'));
            content.append(el('div', 'fw-subtitle', subscriptionStatus));
            return;
        }
        if ((!isActivityEnabled('organisationJobs') || !organisationJobs.length) &&
            (!isActivityEnabled('operations') || !organisationOperations.length))
            content.append(el('div', 'fw-empty', 'No active timers found for the enabled organisation activities.'));
        if (organisationJobs.length) content.append(el('div', 'fw-section-title', 'Organisation jobs'));
        organisationJobs.forEach(job => {
            const card = el('div', 'fw-card');
            card.append(el('div', 'fw-card-title', job.name));
            card.append(el('div', 'fw-time', job.completed ? 'FINISHED' :
                job.seconds !== null ? formatTime(job.seconds) : 'Timer unavailable'));
            card.append(el('div', 'fw-subtitle', job.completed ? 'Completed job — tap to open organisation Heists' : job.status));
            const key = 'org:' + job.name;
            if (job.completed && !acknowledged[key] && organisationId) {
                card.classList.add('fw-organisation-alert');
                card.addEventListener('click', () => {
                    acknowledged[key] = { at:Date.now(), kind:'organisation', name:job.name };
                    GM_setValue(STORE.acknowledged, acknowledged); updateLauncherFlash();
                    const url = heistsUrl(); if (url) location.href = url;
                    scheduleAcknowledgedCheck(key);
                });
            }
            content.appendChild(card);
        });
        if (organisationOperations.length) content.append(el('div', 'fw-section-title', 'Operations'));
        organisationOperations.forEach(op => {
            const card = el('div', 'fw-card');
            card.append(el('div', 'fw-card-title', op.name));
            card.append(el('div', 'fw-time', op.ready ? 'READY' : op.seconds !== null ? formatTime(op.seconds) : 'Timer unavailable'));
            card.append(el('div', 'fw-subtitle', op.ready ? 'Ready to launch' : (op.reward ? 'Reward · ' + op.reward : 'Operation cooldown')));
            const key = operationAckKey(op);
            if (op.ready && !acknowledged[key]) {
                card.classList.add('fw-organisation-alert');
                card.addEventListener('click', () => {
                    acknowledged[key] = { at:Date.now(), kind:'operation', operationKey:op.key };
                    GM_setValue(STORE.acknowledged, acknowledged); updateLauncherFlash();
                    scheduleAcknowledgedCheck(key); render();
                });
            }
            content.appendChild(card);
        });
    }

    async function refreshWars() {
        if (!warsTracking || !sessionToken) return;
        try {
            warsAccess = await backendRequest(API_ORGANISATION_ACCESS, 'GET', undefined, sessionToken);
            if (warsAccess.canViewWars !== true) { warsData = null; return; }
            warsData = await backendRequest(API_ORGANISATION_WARS, 'GET', undefined, sessionToken);
        } catch (error) {
            warsData = { error: error?.message || String(error) };
        }
    }

    function renderWars() {
        content.replaceChildren();
        if (!warsTracking) { content.append(el('div', 'fw-empty', 'War tracking is disabled. Enable it in Settings.')); return; }
        if (!sessionToken || !subscriptionActive) { content.append(el('div', 'fw-empty', 'Wars require an active organisation subscription or free trial, and a registered Flock Clock account.')); return; }
        if (warsAccess?.canViewWars !== true) { content.append(el('div', 'fw-empty', warsData?.error || 'Checking war access…')); return; }
        const role = warsAccess.role || 'Member';
        content.append(el('div', 'fw-section-title', 'War tracker · ' + role));
        const pendingReturns = getWarReturnAlerts().filter(alert => !acknowledged[alert.key]);
        if (pendingReturns.length) {
            content.append(el('div', 'fw-section-title', 'Enemy members returned to Grey'));
            pendingReturns.forEach(alert => {
                const card = el('div', 'fw-card fw-return-alert');
                card.append(el('div', 'fw-card-title', alert.playerName));
                card.append(el('div', 'fw-time', 'RETURNED'));
                card.append(el('div', 'fw-subtitle', 'Was abroad · now Okay · tap to open combat'));
                card.addEventListener('click', () => {
                    acknowledged[alert.key] = { at: Date.now(), kind: 'war-return', playerId: alert.playerId };
                    GM_setValue(STORE.acknowledged, acknowledged);
                    updateLauncherFlash();
                    window.location.href = 'https://playstature.com/index.php?page=combat&target=' +
                        encodeURIComponent(alert.playerId) + '#combat-target';
                });
                content.append(card);
            });
        }
        const payload = warsData?.data || warsData || {};
        const war = payload.activeWar || payload.latestWar || payload.war || null;
        if (!war && !payload.history?.length) content.append(el('div', 'fw-empty', warsData?.error || 'No active or recent war data is available yet.'));
        if (war) {
            const card = el('div', 'fw-card');
            card.append(el('div', 'fw-card-title', war.name || war.opponentName || 'War overview'));
            card.append(el('div', 'fw-time', war.status || 'Active'));
            card.append(el('div', 'fw-subtitle', [war.startedAt ? 'Started ' + new Date(war.startedAt).toLocaleString() : '', war.opponentName || war.opponent || ''].filter(Boolean).join(' · ')));
            content.append(card);
        }
        const metrics = payload.statistics || payload.stats || {};
        const metricGrid = el('div', 'fw-metric-grid');
        Object.entries(metrics).slice(0, 8).forEach(([key, value]) => {
            if (value === null || typeof value === 'object') return;
            const card = el('div', 'fw-metric-card'); card.append(el('div', 'fw-metric-label', key.replace(/([A-Z])/g, ' $1'))); card.append(el('div', 'fw-metric-value', String(value))); metricGrid.append(card);
        });
        if (metricGrid.childElementCount) content.append(metricGrid);
        const refresh = el('button', '', 'Refresh Wars'); refresh.addEventListener('click', async () => { refresh.disabled = true; await refreshWars(); render(); }); content.append(refresh);
        if (warsAccess.canManageWars) { const manage = el('button', '', 'Manage Wars settings'); manage.style.marginLeft = '6px'; manage.addEventListener('click', () => window.open(BACKEND_URL + '/admin/organisation', '_blank')); content.append(manage); }
    }

    function render() {
        personalTab.classList.toggle('active', activeTab === 'personal');
        organisationTab.classList.toggle('active', activeTab === 'organisation');
        warsTab.classList.toggle('active', activeTab === 'wars');
        warsTab.classList.toggle('fw-hidden', !warsTracking);
        if (activeTab === 'personal') renderPersonal();
        else if (activeTab === 'organisation') renderOrganisation();
        else renderWars();
        updateLauncherFlash();
    }

    personalTab.addEventListener('click', () => { activeTab = 'personal'; GM_setValue(STORE.tab, activeTab); render(); });
    organisationTab.addEventListener('click', () => { activeTab = 'organisation'; GM_setValue(STORE.tab, activeTab); render(); });
    warsTab.addEventListener('click', () => { if (!warsTracking) return; activeTab = 'wars'; GM_setValue(STORE.tab, activeTab); refreshWars().finally(render); render(); });

    function applyWindowAppearance() {
        const color = GM_getValue(STORE.background, '#222b24');
        const opacity = Math.max(0, Math.min(100, Number(GM_getValue(STORE.opacity, 100)))) / 100;
        const match = /^#([0-9a-f]{6})$/i.exec(color);
        if (!match) return;
        const hex = match[1], r = parseInt(hex.slice(0,2),16), g = parseInt(hex.slice(2,4),16), b = parseInt(hex.slice(4,6),16);
        panel.style.backgroundColor = `rgba(${r},${g},${b},${opacity})`;
    }

    function closeSettings() {
        settingsOpen = false;
        settingsPanel.classList.add('fw-hidden');
        tabs.classList.remove('fw-hidden');
        content.classList.remove('fw-hidden');
        render();
    }

    function openSettings() {
        settingsOpen = true;
        tabs.classList.add('fw-hidden');
        content.classList.add('fw-hidden');
        settingsPanel.classList.remove('fw-hidden');
        settingsPanel.replaceChildren();

        const addGroup = (title, description) => {
            const group = el('div', 'fw-settings-group');
            group.append(el('div', 'fw-settings-group-title', title));
            if (description) group.append(el('div', 'fw-setting-note', description));
            settingsPanel.append(group);
            return group;
        };
        const addToggle = (container, labelText, initial, onChange, description = '') => {
            const row = el('div', 'fw-setting-row');
            const copy = el('div', 'fw-setting-copy');
            copy.append(el('div', 'fw-setting-label', labelText));
            if (description) copy.append(el('div', 'fw-setting-note', description));
            row.append(copy);
            const toggle = el('input'); toggle.type = 'checkbox'; toggle.checked = initial;
            toggle.addEventListener('change', () => onChange(toggle.checked));
            row.append(toggle);
            container.append(row);
        };

        const trackingGroup = addGroup('Activity tracking', 'Each checkbox independently controls tracking, completion alerts and travel warnings for that activity. Disabled activities are hidden and excluded from alerts; shared API requests may still run for other enabled activities.');
        const setActivityTracking = async (key, enabled) => {
            activityTracking[key] = enabled;
            GM_setValue(STORE.activityTracking, activityTracking);
            if (key === 'personal' || key === 'crew' || key === 'companion' || key === 'chemistry') {
                personalTimers = personalTimers.filter(timer => {
                    if (key === 'personal') return !['crafting', 'brewing', 'hunting', 'scavenging'].includes(timer.activity);
                    if (key === 'crew') return timer.activity !== 'crew_jobs';
                    if (key === 'companion') return timer.activity !== 'companion_training';
                    if (key === 'chemistry') return timer.activity !== 'chemistry_lab';
                    return true;
                });
                personalTravelTimers = personalTravelTimers.filter(timer => {
                    if (key === 'personal') return !['crafting', 'brewing', 'hunting', 'scavenging'].includes(timer.activity);
                    if (key === 'crew') return timer.activity !== 'crew_jobs';
                    if (key === 'companion') return timer.activity !== 'companion_training';
                    if (key === 'chemistry') return timer.activity !== 'chemistry_lab';
                    return true;
                });
            } else if (key === 'organisationJobs') organisationJobs = [];
            else if (key === 'operations') organisationOperations = [];
            render(); updateLauncherFlash();
            await syncTimers();
        };
        addToggle(trackingGroup, 'Personal timers', isActivityEnabled('personal'), enabled => setActivityTracking('personal', enabled), 'Crafting, brewing, hunting and scavenging.');
        addToggle(trackingGroup, 'Crew jobs', isActivityEnabled('crew'), enabled => setActivityTracking('crew', enabled), 'Two-hour lying-low cooldown.');
        addToggle(trackingGroup, 'Companion training', isActivityEnabled('companion'), enabled => setActivityTracking('companion', enabled), 'Three-hour training cooldown; feeding and walking are not tracked.');
        addToggle(trackingGroup, 'Chemistry laboratory', isActivityEnabled('chemistry'), enabled => setActivityTracking('chemistry', enabled), 'Tracks the active professional Chemistry batch after you visit its page.');
        addToggle(trackingGroup, 'Organisation jobs / heists', isActivityEnabled('organisationJobs'), enabled => setActivityTracking('organisationJobs', enabled), 'Organisation job and heist timers from the organisation jobs feed.');
        addToggle(trackingGroup, 'Organisation operations', isActivityEnabled('operations'), enabled => setActivityTracking('operations', enabled), 'Organisation operation readiness and cooldowns.');
        addToggle(trackingGroup, 'Organisation health reporting', isActivityEnabled('organisationHealth'), enabled => setActivityTracking('organisationHealth', enabled), 'Shares your organisation member health statuses with Flock Clock so its leader can receive hospitalisation alerts. Requires org:basic permission.');
        addToggle(trackingGroup, 'War tab tracking', warsTracking, async enabled => { warsTracking = enabled; GM_setValue(STORE.warsTracking, enabled); if (!enabled && activeTab === 'wars') { activeTab = 'personal'; GM_setValue(STORE.tab, activeTab); } if (enabled) await refreshWars(); render(); }, 'Enable or disable the Wars tab and its background refreshes. Requires an active organisation subscription or free trial.');

        settingsPanel.append(el('div', 'fw-section-title', 'Appearance'));
        const colorRow = el('div', 'fw-setting-row');
        colorRow.append(el('label', '', 'Theme colour'));
        const colorInput = el('input'); colorInput.type = 'color';
        colorInput.value = GM_getValue(STORE.background, '#222b24');
        colorInput.addEventListener('input', () => { GM_setValue(STORE.background, colorInput.value); applyWindowAppearance(); });
        colorRow.append(colorInput); settingsPanel.append(colorRow);

        const opacityRow = el('div', 'fw-setting-row');
        opacityRow.append(el('label', '', 'Opacity'));
        const opacityControl = el('div'); opacityControl.style.cssText = 'display:flex;align-items:center;gap:8px';
        const opacityInput = el('input'); opacityInput.type = 'range'; opacityInput.min = '0'; opacityInput.max = '100'; opacityInput.step = '5';
        opacityInput.value = String(GM_getValue(STORE.opacity, 100));
        const opacityValue = el('span', '', opacityInput.value + '%');
        opacityInput.addEventListener('input', () => {
            opacityValue.textContent = opacityInput.value + '%';
            GM_setValue(STORE.opacity, Number(opacityInput.value)); applyWindowAppearance();
        });
        opacityControl.append(opacityInput, opacityValue); opacityRow.append(opacityControl); settingsPanel.append(opacityRow);
        settingsPanel.append(el('div', 'fw-setting-note', 'Choose any theme colour with the colour wheel. Your choice is saved automatically.'));

        settingsPanel.append(el('div', 'fw-section-title', 'Account access'));
        const accountStatus = el('div', 'fw-access-status', subscriptionStatus);
        settingsPanel.append(accountStatus);
        settingsPanel.append(el('div', 'fw-setting-note',
            'Your STATURE API key is stored locally in Tampermonkey. It is sent to the Flock Clock server for account registration. Your session token is also stored locally.'));
        const accountActions = el('div', 'fw-setting-actions');
        const registerButton = el('button', '', 'Register / refresh access');
        registerButton.addEventListener('click', async () => {
            registerButton.disabled = true; registerButton.textContent = 'Checking...';
            await registerWithBackend(); accountStatus.textContent = subscriptionStatus;
            registerButton.disabled = false; registerButton.textContent = 'Register / refresh access';
        });
        accountActions.append(registerButton); settingsPanel.append(accountActions);

        const actions = el('div', 'fw-setting-actions');
        const keyButton = el('button', '', 'Change API key');
        keyButton.addEventListener('click', async () => {
            if (askForKey()) { accountStatus.textContent = 'Registering account...'; await registerWithBackend(); accountStatus.textContent = subscriptionStatus; await syncTimers(); }
        });
        const resetButton = el('button', '', 'Reset appearance');
        resetButton.addEventListener('click', () => {
            GM_setValue(STORE.background, '#222b24'); GM_setValue(STORE.opacity, 100);
            colorInput.value = '#222b24'; opacityInput.value = '100'; opacityValue.textContent = '100%'; applyWindowAppearance();
        });
        const doneButton = el('button', '', 'Done'); doneButton.addEventListener('click', closeSettings);
        actions.append(keyButton, resetButton, doneButton); settingsPanel.append(actions);
    }

    settingsButton.addEventListener('click', () => settingsOpen ? closeSettings() : openSettings());
    minimizeButton.addEventListener('click', closeClock);

    function savePositionAndSize() {
        const r = panel.getBoundingClientRect();
        GM_setValue(STORE.left, Math.round(r.left)); GM_setValue(STORE.top, Math.round(r.top));
        GM_setValue(STORE.width, Math.round(r.width)); GM_setValue(STORE.height, Math.round(r.height));
    }
    function startPointer(event, mode) {
        if (event.button !== undefined && event.button !== 0) return;
        pointerMode = mode; pointerStartX = event.clientX; pointerStartY = event.clientY;
        const r = panel.getBoundingClientRect();
        startLeft = r.left; startTop = r.top; startWidth = r.width; startHeight = r.height;
        event.preventDefault();
    }
    header.addEventListener('pointerdown', event => { if (!event.target.closest('button')) startPointer(event, 'drag'); });
    resizeHandle.addEventListener('pointerdown', event => startPointer(event, 'resize'));
    document.addEventListener('pointermove', event => {
        if (!pointerMode) return;
        const dx = event.clientX - pointerStartX, dy = event.clientY - pointerStartY;
        if (pointerMode === 'drag') {
            panel.style.left = Math.max(0, Math.min(innerWidth - 80, startLeft + dx)) + 'px';
            panel.style.top = Math.max(0, Math.min(innerHeight - 40, startTop + dy)) + 'px';
        } else {
            panel.style.width = Math.max(290, Math.min(innerWidth - startLeft - 8, startWidth + dx)) + 'px';
            panel.style.height = Math.max(240, Math.min(innerHeight - startTop - 8, startHeight + dy)) + 'px';
        }
    });
    function stopPointer() { if (pointerMode) { pointerMode = ''; savePositionAndSize(); } }
    document.addEventListener('pointerup', stopPointer);
    document.addEventListener('pointercancel', stopPointer);
    applyWindowAppearance();

    function tickTimers() {
        personalTimers.forEach(timer => {
            if (Number.isFinite(timer.endsAt))
                timer.seconds = Math.max(0, Math.ceil((timer.endsAt - Date.now()) / 1000));
        });
        organisationJobs.forEach(job => {
            if (job.completed || !Number.isFinite(job.endsAt)) return;
            job.seconds = Math.max(0, Math.ceil((job.endsAt - Date.now()) / 1000));
            if (job.seconds <= 0) job.completed = true;
        });
        updateOperationCountdowns();
        if (panel.classList.contains('fw-open') && !settingsOpen && !lastError) render();
        updateLauncherFlash();
    }

    function scheduleAcknowledgedCheck(key) {
        if (pendingAckCheckTimers.has(key)) return;
        const record = acknowledged[key]; if (!record) return;
        pendingAckCheckTimers.add(key);
        const remaining = Math.max(0, 60000 - (Date.now() - Number(record.at || Date.now())));
        setTimeout(() => { pendingAckCheckTimers.delete(key); checkAcknowledgedActivity(key); }, remaining);
    }
    function scheduleAllAcknowledgedChecks() { Object.keys(acknowledged).forEach(scheduleAcknowledgedCheck); }

    async function checkAcknowledgedActivity(key) {
        const record = acknowledged[key]; if (!record) return;
        if (record.kind === 'personal' && !(record.activity === 'crew_jobs' ? isActivityEnabled('crew') : record.activity === 'companion_training' ? isActivityEnabled('companion') : record.activity === 'chemistry_lab' ? isActivityEnabled('chemistry') : isActivityEnabled('personal'))) return;
        if (record.kind === 'organisation' && !isActivityEnabled('organisationJobs')) return;
        if (record.kind === 'operation' && !isActivityEnabled('operations')) return;
        await syncTimers();
        if (record.kind === 'personal' && !(record.activity === 'crew_jobs' ? isActivityEnabled('crew') : record.activity === 'companion_training' ? isActivityEnabled('companion') : record.activity === 'chemistry_lab' ? isActivityEnabled('chemistry') : isActivityEnabled('personal'))) return;
        if (record.kind === 'organisation' && !isActivityEnabled('organisationJobs')) return;
        if (record.kind === 'operation' && !isActivityEnabled('operations')) return;
        let activityStarted = false;
        if (record.kind === 'personal') {
            const timer = personalTimers.find(t => t.activity === record.activity);
            activityStarted = Boolean(timer && timer.seconds > 0);
        } else if (record.kind === 'operation') {
            const op = organisationOperations.find(item => item.key === record.operationKey);
            if (op && op.ready) {
                delete acknowledged[key]; completedSnapshot[key] = true;
                GM_setValue(STORE.acknowledged, acknowledged); updateLauncherFlash();
                if (panel.classList.contains('fw-open')) render();
                return;
            }
            activityStarted = !op || !op.ready;
        } else {
            activityStarted = organisationJobs.some(job => job.name === record.name &&
                !job.completed && (job.seconds === null || job.seconds > 0));
        }
        if (activityStarted) { delete acknowledged[key]; delete completedSnapshot[key]; }
        else {
            delete acknowledged[key];
            if (record.kind === 'operation') delete completedSnapshot[key];
            else completedSnapshot[key] = true;
        }
        GM_setValue(STORE.acknowledged, acknowledged); updateLauncherFlash();
        if (panel.classList.contains('fw-open') && !settingsOpen) render();
    }

    async function syncTimers() {
        if (!pollingLeader || syncing) return;
        // Chemistry batch data is stored in shared userscript storage, so a
        // Chemistry page open in another tab can be picked up by the leader.
        chemistryBatch = GM_getValue(STORE.chemistryBatch, chemistryBatch);
        if (!apiKey) {
            showError('No API key entered. Click the gear icon to add your STATURE API key.');
            return;
        }
        syncing = true;
        captureChemistryBatchFromPage();
        footerStatus.textContent = 'Updating...';
        try {
            if (hasPersonalActivityEnabled()) {
                let personalResult = null;
                let companionResult = null;
                if (isActivityEnabled('personal') || isActivityEnabled('companion')) {
                    personalResult = await request(API_PERSONAL);
                }
                if (isActivityEnabled('companion')) {
                    try {
                        // Companion details are part of the user profile, not the timers selection.
                        companionResult = await request(API_PROFILE);
                    } catch (companionError) {
                        console.warn('[Flock Clock] Could not refresh companion profile:', companionError);
                    }
                }
                personalTimers = parsePersonalTimers(personalResult, companionResult);
                personalTravelTimers = parsePersonalTravelTimers(personalResult, companionResult);
            } else { personalTimers = []; personalTravelTimers = []; }
            if (isActivityEnabled('chemistry')) {
                const chemistryTimer = getChemistryBatchTimer();
                if (chemistryTimer) {
                    personalTimers = personalTimers.filter(timer => timer.activity !== 'chemistry_lab');
                    personalTravelTimers = personalTravelTimers.filter(timer => timer.activity !== 'chemistry_lab');
                    personalTimers.push({ ...chemistryTimer });
                    personalTravelTimers.push({ ...chemistryTimer });
                }
            }

            // Organisation polling runs only while at least one organisation activity is enabled.
            if (hasOrganisationActivityEnabled() && (subscriptionActive || !organisationIdentityChecked)) {
                try {
                    const response = await request(API_ORGANISATION);
                    const detectedId = extractOrganisationId(response);
                    if (detectedId) { organisationId = detectedId; organisationIdentityChecked = true; }
                    else if (!organisationIdentityChecked) organisationIdentityChecked = false;

                    if (subscriptionActive) {
                        organisationJobs = isActivityEnabled('organisationJobs') ? parseOrganisationJobs(response) : [];
                        organisationOperations = isActivityEnabled('operations') ? parseOrganisationOperations(response) : [];
                        await reportOrganisationReadiness(response);
                    } else {
                        organisationJobs = [];
                        organisationOperations = [];
                    }
                } catch (error) {
                    console.error('[Flock Clock] Organisation API error:', error);
                    if (subscriptionActive && !organisationJobs.length && !organisationOperations.length)
                        footerStatus.textContent = 'Personal connected · Organisation API unavailable';
                }
            } else if (!hasOrganisationActivityEnabled() || !subscriptionActive) {
                organisationJobs = [];
                organisationOperations = [];
            }

            // Organisation Health uses a separate basic-only API request. This keeps
            // hospital monitoring independent of jobs/operations permissions and toggles.
            if (isActivityEnabled('organisationHealth') && subscriptionActive && Date.now() - lastOrganisationHealthPollAt >= 60000) {
                lastOrganisationHealthPollAt = Date.now();
                try {
                    const healthResponse = await request(API_ORGANISATION_BASIC);
                    const detectedId = extractOrganisationId(healthResponse);
                    if (detectedId) { organisationId = detectedId; organisationIdentityChecked = true; }
                    await reportOrganisationHealth(healthResponse);
                } catch (healthError) {
                    console.warn('[Flock Clock] Organisation Health API request failed:', healthError);
                    if (String(healthError?.message || '').includes('403')) footerStatus.textContent = 'Organisation Health needs STATURE org:basic permission';
                }
            }

            lastError = '';
            if (subscriptionActive) footerStatus.textContent = organisationId ? 'Connected · Org ' + organisationId : 'Connected · Org ID unavailable';
            else footerStatus.textContent = hasPersonalActivityEnabled() ? 'Personal connected · Organisation access inactive' : 'Activity tracking paused · Organisation access inactive';
            if (panel.classList.contains('fw-open') && !settingsOpen) render();
            updateLauncherFlash();
        } catch (error) {
            showError(error?.message || String(error));
        } finally { syncing = false; broadcastTabSnapshot(); }
    }


    // Travel safety warning: intercept STATURE's city departure form before its
    // inline confirm() handler, then show the tracked timers due during the trip.
    let travelWarningOpen = false;

    function getTravelDurationSeconds(form) {
        const transport = form.querySelector('select[name="transport"]');
        const selected = transport?.selectedOptions?.[0];
        const text = String(selected?.textContent || '');
        const match = text.match(/(\d+)\s*min/i);
        if (match) return Number(match[1]) * 60;
        const fallback = form.querySelector('.tr-city-head .sv-lv')?.textContent || '';
        const fallbackMatch = fallback.match(/(\d+)\s*min/i);
        return fallbackMatch ? Number(fallbackMatch[1]) * 60 : null;
    }

    function getTravelWarnings(totalAwaySeconds) {
        if (!Number.isFinite(totalAwaySeconds) || totalAwaySeconds <= 0) return [];
        const tripEndsAt = Date.now() + totalAwaySeconds * 1000;
        const warnings = [];
        const add = (group, name, endsAt, detail) => {
            if (!Number.isFinite(endsAt) || endsAt > tripEndsAt || endsAt < Date.now()) return;
            warnings.push({ group, name, seconds: Math.max(0, Math.ceil((endsAt - Date.now()) / 1000)), detail });
        };

        if (isActivityEnabled('personal')) {
            personalTravelTimers.forEach(timer => {
                if (['crew_jobs', 'crew', 'companion_training'].includes(timer.activity)) return;
                add('Personal timer', timer.name, Number(timer.endsAt),
                    timer.activity === 'companion_training' ? 'Companion training' : timer.activity);
            });
        }
        if (isActivityEnabled('crew')) {
            personalTravelTimers.forEach(timer => {
                if (timer.activity === 'crew_jobs' || timer.activity === 'crew')
                    add('Crew job', timer.name, Number(timer.endsAt), 'Crew jobs cooldown');
            });
        }
        if (isActivityEnabled('chemistry')) {
            personalTravelTimers.forEach(timer => {
                if (timer.activity === 'chemistry_lab')
                    add('Chemistry batch', timer.name, Number(timer.endsAt), 'Professional laboratory batch completes');
            });
        }
        if (isActivityEnabled('companion')) {
            personalTravelTimers.forEach(timer => {
                if (timer.activity === 'companion_training')
                    add('Companion training', timer.name, Number(timer.endsAt), 'Companion training cooldown');
            });
        }
        if (hasOrganisationActivityEnabled() && subscriptionActive) {
            if (isActivityEnabled('organisationJobs')) {
                organisationJobs.forEach(job => {
                    if (!job.completed && job.endsAt !== null && job.endsAt !== undefined && Number.isFinite(Number(job.endsAt)))
                        add('Heist / organisation job', job.name, Number(job.endsAt), 'Organisation timer');
                });
            }
            if (isActivityEnabled('operations')) {
                organisationOperations.forEach(operation => {
                    if (operation.ready) return;
                    let endsAt = operation.readyAt !== null && operation.readyAt !== undefined && Number.isFinite(Number(operation.readyAt)) && Number(operation.readyAt) > 0
                        ? Number(operation.readyAt) * 1000
                        : operation.endsAt !== null && operation.endsAt !== undefined ? Number(operation.endsAt) : NaN;
                    add('Organisation operation', operation.name, endsAt, 'Operation becomes available');
                });
            }
        }
        warnings.sort((a, b) => a.seconds - b.seconds);
        return warnings;
    }

    function closeTravelWarning(overlay) {
        if (overlay?.isConnected) overlay.remove();
        travelWarningOpen = false;
    }

    function showTravelWarning(form, submitter) {
        if (travelWarningOpen) return;
        const durationSeconds = getTravelDurationSeconds(form);
        // STATURE's return journey takes the same time as the outbound journey.
        const totalAwaySeconds = durationSeconds === null ? null : durationSeconds * 2;
        const warnings = getTravelWarnings(totalAwaySeconds);
        const destination = String(form.querySelector('input[name="city"]')?.value ||
            form.querySelector('.tr-city-head h3')?.textContent || 'your destination')
            .replace(/[_-]+/g, ' ')
            .replace(/\b\w/g, c => c.toUpperCase());
        const durationLabel = durationSeconds === null
            ? 'Journey duration could not be determined from the selected transport.'
            : 'Estimated time away: ' + formatTravelMinutes(totalAwaySeconds);

        const overlay = el('div', 'fw-travel-overlay');
        overlay.style.cssText = 'position:fixed;inset:0;z-index:2147483647;background:rgba(0,0,0,.76);display:flex;align-items:center;justify-content:center;padding:16px;font:14px Arial,sans-serif;color:#eaf0f6';
        const dialog = el('section', 'fw-travel-dialog');
        dialog.setAttribute('role', 'dialog');
        dialog.setAttribute('aria-modal', 'true');
        dialog.setAttribute('aria-labelledby', 'fw-travel-title');
        dialog.style.cssText = 'width:min(520px,100%);max-height:min(80vh,680px);overflow:auto;background:#222b24;border:1px solid #607363;border-radius:12px;box-shadow:0 12px 45px #000b;padding:18px;box-sizing:border-box';
        const title = el('h2', '', 'Before you travel to ' + destination);
        title.id = 'fw-travel-title';
        title.style.cssText = 'font-size:19px;margin:0 0 8px;color:#fff';
        dialog.append(title);
        const duration = el('p', '', durationLabel);
        duration.style.cssText = 'margin:0 0 14px;color:#c1cedb;line-height:1.45';
        dialog.append(duration);

        if (durationSeconds === null) {
            const note = el('p', '', 'Flock Watch could not calculate the selected journey time, so it cannot reliably predict which timers will finish before arrival.');
            note.style.cssText = 'padding:10px;background:#594729;border:1px solid #a98648;border-radius:7px;line-height:1.45';
            dialog.append(note);
        } else if (warnings.length) {
            // Highlight every activity that may become ready while the player is away.
            // The warning is deliberately limited to this travel dialog; normal activity UI is unchanged.
            const riskStyle = el('style');
            riskStyle.textContent = `
                @keyframes fw-travel-risk-flash {
                    0%, 100% { background:#4a3035; border-color:#ff5968; box-shadow:0 0 0 1px #ff596855, 0 0 12px #ff263b88; }
                    50% { background:#8b2633; border-color:#ffb0b8; box-shadow:0 0 0 2px #ff5968aa, 0 0 22px #ff263bcc; }
                }
                .fw-travel-risk-card { animation:fw-travel-risk-flash .85s steps(2, end) infinite; }
                @media (prefers-reduced-motion: reduce) {
                    .fw-travel-risk-card { animation:none; background:#672b34 !important; border:2px solid #ff5968 !important; box-shadow:0 0 10px #ff263b88 !important; }
                }
            `;
            dialog.append(riskStyle);
            const intro = el('p', '', 'Activities becoming available while you are away:');
            intro.style.cssText = 'margin:0 0 9px;line-height:1.45';
            dialog.append(intro);
            const list = el('div');
            list.style.cssText = 'display:grid;gap:7px;margin-bottom:15px';
            warnings.forEach(item => {
                const card = el('div', 'fw-travel-risk-card');
                card.style.cssText = 'border:1px solid #ff5968;border-radius:7px;padding:9px 10px;animation:fw-travel-risk-flash .85s steps(2, end) infinite';
                const row = el('div');
                row.style.cssText = 'display:flex;justify-content:space-between;gap:12px;align-items:flex-start';
                const name = el('strong', '', item.name);
                name.style.cssText = 'font-size:13px;overflow-wrap:anywhere';
                const time = el('strong', '', 'in ' + formatTravelMinutes(item.seconds));
                time.style.cssText = 'font-size:12px;color:#ffd27b;white-space:nowrap';
                row.append(name, time);
                const type = el('div', '', item.group);
                type.style.cssText = 'font-size:11px;color:#b8c6d5;margin-top:4px';
                card.append(row, type);
                list.append(card);
            });
            dialog.append(list);
        } else {
            const clear = el('p', '', durationSeconds === null
                ? 'No timer prediction is available.'
                : 'No tracked personal or organisation timers are expected to finish during this round trip.');
            clear.style.cssText = 'padding:11px;background:#263f37;border:1px solid #477b64;border-radius:7px;line-height:1.45;margin:0 0 15px';
            dialog.append(clear);
        }

        const footer = el('div');
        footer.style.cssText = 'display:flex;justify-content:flex-end;gap:9px;flex-wrap:wrap;margin-top:14px';
        const stay = el('button', '', 'Stay here');
        stay.type = 'button';
        stay.style.cssText = 'border:1px solid #718196;border-radius:7px;padding:10px 15px;background:#303b49;color:#fff;font-weight:700;cursor:pointer';
        stay.addEventListener('click', () => closeTravelWarning(overlay));
        const go = el('button', '', 'Continue travel');
        go.type = 'button';
        go.style.cssText = 'border:1px solid #8a9eb4;border-radius:7px;padding:10px 15px;background:#52677f;color:#fff;font-weight:700;cursor:pointer';
        go.addEventListener('click', () => {
            closeTravelWarning(overlay);
            form.removeAttribute('onsubmit');
            form.dataset.fwTravelApproved = '1';
            if (typeof form.requestSubmit === 'function') form.requestSubmit(submitter || undefined);
            else form.submit();
        });
        footer.append(stay, go);
        dialog.append(footer);
        overlay.append(dialog);
        overlay.addEventListener('click', event => { if (event.target === overlay) closeTravelWarning(overlay); });
        document.addEventListener('keydown', function escapeTravel(event) {
            if (event.key === 'Escape' && overlay.isConnected) {
                closeTravelWarning(overlay);
                document.removeEventListener('keydown', escapeTravel);
            }
        });
        (document.body || document.documentElement).append(overlay);
        travelWarningOpen = true;
        stay.focus();
    }

    document.addEventListener('submit', event => {
        const form = event.target;
        if (!(form instanceof HTMLFormElement) || !form.matches('form.tr-city')) return;
        if (form.dataset.fwTravelApproved === '1') {
            delete form.dataset.fwTravelApproved;
            return;
        }
        event.preventDefault();
        event.stopImmediatePropagation();
        showTravelWarning(form, event.submitter || form.querySelector('button.ct-go[type="submit"]'));
    }, true);


    scheduleAllAcknowledgedChecks();
    GM_registerMenuCommand('Flock Clock: Open timers / settings', () => { mountLauncher(); openClock(); });
    GM_registerMenuCommand('Flock Clock: Change API key', () => settingsButton.click());

    async function start() {
        captureChemistryBatchFromPage();
        if (!apiKey) askForKey();
        render();
        if (!apiKey) {
            showError('No API key entered. Click the gear icon to add your STATURE API key.');
            return;
        }
        // A tab with no current lease waits for the shared election; only the
        // winner registers, checks subscription, and polls STATURE.
        try {
            const raw = localStorage.getItem(TAB_STATE_KEY);
            if (raw) applyTabSnapshot(JSON.parse(raw));
        } catch (_) {}
        attemptPollingLeadership();
        if (!leaderHeartbeatHandle) leaderHeartbeatHandle = setInterval(attemptPollingLeadership, TAB_HEARTBEAT_MS);
    }
    start();
    setInterval(() => { if (pollingLeader) { syncTimers(); if (warsTracking) refreshWars(); } }, API_INTERVAL);
    setInterval(() => { if (pollingLeader) checkVeterinaryAidStatus(); }, HOSPITAL_CHECK_INTERVAL);
    setInterval(tickTimers, DISPLAY_INTERVAL);
    setInterval(() => {
        const previousReadyAt = Number(chemistryBatch?.readyAt || 0);
        captureChemistryBatchFromPage();
        if (pollingLeader && Number(chemistryBatch?.readyAt || 0) !== previousReadyAt) syncTimers();
    }, 5000);
    setInterval(async () => {
        if (!pollingLeader || !apiKey) return;
        if (!sessionToken) await registerWithBackend();
        else { await refreshSubscription(); if (warsTracking) await refreshWars(); }
        await syncTimers();
    }, SUBSCRIPTION_INTERVAL);
})();
