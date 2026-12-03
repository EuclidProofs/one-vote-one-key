<div align="center">

# One Vote, One Key

**Signer-State Safety for Post-Quantum Consensus on Solana**

Euclid Research · Technical Report · December 2026

[![Lean proofs](https://github.com/EuclidProofs/one-vote-one-key/actions/workflows/lean.yml/badge.svg)](https://github.com/EuclidProofs/one-vote-one-key/actions/workflows/lean.yml)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![Code: MIT](https://img.shields.io/badge/code-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4-14213D.svg)](https://lean-lang.org)

### [📄 Read the paper (PDF)](paper/euclid-one-vote-one-key.pdf)

<a href="paper/euclid-one-vote-one-key.pdf"><img src="assets/paper-preview.png" width="520" alt="First page of the paper"></a>

</div>

---

## Abstract

Quantumglow, the proposed post-quantum adaptation of Solana's Alpenglow consensus, replaces BLS vote signatures with **Ax**, a stateful hash-based scheme in the XMSS family. Each validator holds one-time keys bound to each slot and message type, so signing two different messages with the same key is both equivocation and a leak of forgery material. The Alpenglow white paper notes that a node that never equivocates never reuses a key.

This report studies the converse obligation: what a validator must do so that it never equivocates **across crashes, restarts, backup restores and failover**. We prove in Lean 4 that two operational rules suffice, and that each is necessary; that one shared protection record keeps any number of concurrent replicas safe, while per-machine records fail under split-brain; and we map the results onto Ax's per-slot key layout, ending with six operational requirements for validator clients and operators.

## Machine-checked results

All results are in [`lean/OtsIndexSafety.lean`](lean/OtsIndexSafety.lean), use the Lean 4 core library only (no Mathlib), and are re-checked by CI on every push. CI rejects any `sorry` and prints the kernel's axiom report.

| Paper | Statement | Lean name |
|---|---|---|
| Thm 4.1 | Record-before-sign + fresh restart ⇒ no one-time key is ever reused | `Euclid.OTS.no_reuse` |
| Thm 4.2 | Without record-before-sign, one crash reuses a key | `Euclid.OTS.naive_reuses` |
| Thm 4.3 | Without fresh restart, a stale restore reuses a key | `Euclid.OTS.stale_reuses` |
| Prop 4.4 | The safe rules still allow signing | `Euclid.OTS.safe_can_sign` |
| Thm 5.1 | One shared protection record is safe for any number of replicas | `Euclid.OTS.Shared.shared_no_reuse` |
| Thm 5.2 | Per-machine records reuse a key under split-brain | `Euclid.OTS.Local.split_brain_reuses` |
| Thm 6.1 | Keys that admit only one message (Ax 0-bit messages) can never leak | `Euclid.OTS.fixed_message_no_reuse` |

### Operational requirements (Section 7)

1. **Record before release.** Durably record (slot, message type, key position, message) before broadcasting a vote.
2. **Never resume from a stale record.** Snapshots and backups must not carry signer state forward unreconciled.
3. **Re-send, never re-sign.** Store and re-broadcast signature bytes unless signing is proven deterministic.
4. **One record across replicas.** Route every signature from every replica through a single linearisable protection record.
5. **Record key positions, not just flags.** Fallback key-to-block assignments are state too.
6. **Fail closed.** If the record can't be confirmed, skip the vote.

### What is and is not proved

- **Proved:** the operational rules above guarantee one-time-key safety in the model, on every execution; each rule is necessary.
- **Not proved:** that any validator client (Agave, Firedancer) follows these rules; that storage layers provide the durability and atomicity assumed; that Ax's cryptography is secure. That key reuse enables forgery is taken from the literature. **This is a rulebook, not an audit.**

## Verify it yourself

With [elan](https://github.com/leanprover/elan) installed:

```bash
git clone https://github.com/EuclidProofs/one-vote-one-key.git
cd one-vote-one-key
lake build                                  # kernel-checks every proof
lake env lean lean/OtsIndexSafety.lean      # prints the axiom report
```

## Repository layout

```
.
├── paper/
│   ├── euclid-one-vote-one-key.pdf   # the paper
│   └── euclid-one-vote-one-key.tex   # LaTeX source (XeLaTeX)
├── lean/
│   └── OtsIndexSafety.lean           # all mechanised results
├── assets/paper-preview.png
├── lakefile.toml · lean-toolchain
└── .github/workflows/lean.yml        # CI: build, reject sorry, print axioms
```

To rebuild the PDF: `cd paper && latexmk -xelatex euclid-one-vote-one-key.tex`.

## Related work by Euclid Research

- [Formal Verification as Infrastructure](https://github.com/EuclidProofs/formal-verification-as-infrastructure): Lean 4 foundations and Sealevel parallel-execution proofs.

## Citation

```bibtex
@techreport{euclid2026onevoteonekey,
  author      = {{Euclid Research}},
  title       = {One Vote, One Key: Signer-State Safety for Post-Quantum Consensus on Solana},
  institution = {Euclid Research},
  year        = {2026},
  month       = dec,
  url         = {https://github.com/EuclidProofs/one-vote-one-key}
}
```

## Licence

The paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the Lean source under the MIT Licence. See [LICENSE](LICENSE).

---

<sub>This report analyses a published research design (Alpenglow white paper v1.2, Section 5), not any validator client. It is not a security audit or a guarantee regarding any implementation.</sub>
