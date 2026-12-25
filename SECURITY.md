# Security Policy

## Scope & Defensive-Only Verification Posture

`ConformalPidCert` is a defensive-only formal verification and cross-language parity repository certifying Conformal PID Control, nonlinear saturating integrators, and online Conformal Risk Control (`arXiv:2307.16895`) in Pure-`Init` Lean `4.37.0` paired with a zero-dependency exact-rational and outward-interval Python reference engine.

- **Fail-closed safety gates:** Outward IEEE-754 interval verification and exact rational controller bounds reject silent saturation failures, unbounded scorecasters, unbounded continuous losses, and Appendix D finite-set clipping collapses.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_pid_audit.py` operates strictly read-only (`?mode=ro`, `0` mutations to external state or SQLite stores, `0 B` GPU) and emits path-redacted receipts with a deterministic CI fallback fixture.
- **Zero external network calls:** All proofs, parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `ConformalPidCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
