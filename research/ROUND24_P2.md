# ROUND24 P2 — S86 Span-Six Envelope Block Certificate

**Deliverable:** `scratch-codex/persist-b/S86SpanSixEnvelopeBlockCertificate.lean`

## Build

- md5 (source): `2dd10b3dfaded225bebdc9f6486cd0bc`
- md5 (olean): `b9af2565ce7c33008b035c2bbf77cd89`
- EXIT: `0`
- wall: `60s` (successful run; S83 dependency olean built first, separately)

Command (exact gate):

```
cd /root/langtonsant/scratch-codex/persist-b
LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d" \
  /usr/local/bin/lean -M1536 -DwarningAsError=true -o S86SpanSixEnvelopeBlockCertificate.olean S86SpanSixEnvelopeBlockCertificate.lean
```

## Measured block-size limit (`decide +kernel` on `checkBlock 18 lo hi = true`, `-M1536`)

- width **512**: OOM ("excessive memory consumption"), universally.
- width **256**: OK for empty blocks + 12 of 14 populated blocks; OOM on the two
  hardest survivor blocks (`k=40` → `0x0285b`, `k=176` → `0x0b0d2`).
- width **192**: OK for the two hardest survivor blocks.
- **Largest uniformly-safe width measured: 192** (256 fails on 2 hard words).

## Kernel-certified vs Python-evidence

**Kernel-certified (this file, `decide +kernel`, zero `sorry`/`axiom`/`opaque`):**

- `checkBlock` + `s86_block_sound` (the block-decomposition reduction).
- 14 populated blocks (width 256, except `k=40`,`k=176` at width 192) covering
  **all 16 `Candidate 18` survivors** of the minimal `m=1, P=18` cell — each
  block proves `∀ c ∈ block, ¬Candidate ∨ ¬Consistent`.
- 2 empty range-endpoint blocks: `[0,256)` and `[261888,262144)`.
- `s86_witness_block_populated` (non-vacuity: block `[0x0285b, 0x0285b+1)` is
  non-empty and contains `Candidate 18` word `0x0285b`).
- Total words kernel-checked: ≈ 3968 of 262144.

**Python-evidence only (BP141 probe `bp141_span_six_m_small_probe.py`):**

- The remaining ~258176 words of the `P=18` range (the empty blocks between the
  14 populated blocks), stated open as `s86_p18_full_block_certificate`.
- The full envelope `s86_envelope_open` (`m=1, P≤58`; `m=2, P≤52`) — open,
  identical to `S83.SpanSixEnvelopeEmpty`.

## Axiom audit (`#print axioms`)

All axiom sets ⊆ `{propext, Classical.choice, Quot.sound}`:

- `s86_block_sound`: `[propext, Classical.choice, Quot.sound]`
- `checkBlock`, `s86_p18_full_block_certificate`: `[propext]`
- 16 block theorems + `s86_witness_block_populated`: `[propext]` each
- `s86_envelope_open`: no axioms
- **Axiom-free count: 1** (`s86_envelope_open`); no declaration outside the
  allowed set. No `sorry`/`axiom`/`opaque`/`native_decide`/`unsafe`/
  `implemented_by`/`Lean.ofReduceBool` in source (only docstring mentions).
