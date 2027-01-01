# Continuous Yang–Mills research

[Live status](STATUS.md) · [Saved reports](results/) · [Current proof obligations](../WILSON_SWARM_STATUS.md)

Three local Codex workers pursue the posterior integral, the transfer and interior-coupling estimates, and the continuum construction. Each worker starts another pass as soon as its previous report is saved. The old six-hour automation is paused. Only one controller runs at a time.

The project remains open. Every saved report is a research draft. A completed pass records work and says nothing about whether the argument is correct.

## Control the workers

Check the last activity and whether the service is running in the current macOS login session.

~~~sh
/usr/bin/python3 -B "$HOME/Library/Application Support/YangMillsSwarm/manager.py" status
~~~

Stop all three local workers and keep them paused across logins. This interrupts incomplete work. Saved reports remain on disk.

~~~sh
/usr/bin/python3 -B "$HOME/Library/Application Support/YangMillsSwarm/manager.py" stop
~~~

Resume after a manual pause.

~~~sh
/usr/bin/python3 -B "$HOME/Library/Application Support/YangMillsSwarm/manager.py" start
~~~

## What runs

The per-user LaunchAgent is stored at `~/Library/LaunchAgents/local.yangmills.swarm.plist`. It starts the controller on login. The program, state, tests and pause flags are in `~/Library/Application Support/YangMillsSwarm/`. The job uses your existing Codex CLI and ChatGPT login. Work consumes your Codex allowance. No automatic credit purchases, plan changes, cloud machines or power-setting changes were configured.

The controller requests read-only, ephemeral Codex sessions with web search and nested agents disabled. Workers analyze local proof documents and run read-only checks. The controller saves structured reports under `results/`, updates `STATUS.md` and `status.json`, and points researchers to earlier findings. It never executes reports as code. The service does not post updates to chat, commit files, push changes or message others. The Codex service receives task context as in other local Codex sessions.

The status file normally refreshes about every 15 seconds. A worker marked working has started its Codex turn. The event time in the JSON file records the most recent CLI activity and can lag during reasoning. Check the service and timestamps if a snapshot appears stale. The Mac must be awake, logged in and online. Outages, rate limits, login expiry or less than 2 GiB of free disk space can delay new work. Failed passes are retried with backoff. A worker with no CLI activity events for an hour is restarted. There is no scheduled wait between successful passes.

## Proof review

A candidate must cover the full unconditional theorem, including existence, nontriviality and a positive physical gap for the required groups. The two other tracks check a candidate independently when they finish their current work. A rejection returns the project to research. Two favorable audits of the same candidate pause the service for confirmation. Review the proposed proof and both reports before treating a result as verified. Matching agent opinions cannot certify a theorem.

## Controller checks

Run the offline tests without disturbing live workers.

~~~sh
/usr/bin/python3 -B "$HOME/Library/Application Support/YangMillsSwarm/selftest.py"
~~~

The test uses temporary directories and simulated workers. It checks immediate restart, stopping, error handling, candidate rejection and the two-review stop condition. The project proof checks are in the [research handoff](../WILSON_SWARM_STATUS.md).

