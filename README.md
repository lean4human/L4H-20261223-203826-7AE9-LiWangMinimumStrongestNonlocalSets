# Minimum strongest-nonlocal pure-state sets

## Original statement

For all $N\ge2$ and $d_i\ge2$, the least strongest-nonlocal orthogonal pure-state set size is $\max_i(1+\prod_{j\ne i}d_j)$.

## Source or original work

Mao-Sheng Li and Yan-Ling Wang, Bounds on the smallest sets of quantum states with special quantum nonlocality, Quantum 7, 1101 (2023), version of record.

## Definitions and assumptions

At least two parties and all local complex dimensions at least two. Strongest nonlocality requires scalar orthogonality-preserving effects on both sides of every bipartition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5: More examples with strongest nonlocality

https://quantum-journal.org/papers/q-2023-09-07-1101/pdf/

Paper 6b2b77cc5291bc5a93a939da / 17 / section-5

SHA-256: d4242ee78edeb486b43d08977385d16976638e417b9ff2c11ebfae09d8caddc3

§5 pp. 8–9, Conjecture 1(b), clause on p. 9

There exists some orthogonal set $S$ of pure states in $\mathcal H$ such that it is of strongest nonlocality and $|S|=\max_i\{\widehat d_i+1\}$. That is, $S(d_1,d_2,\ldots,d_N)=\max_i\{\widehat d_i+1\}$ where $\widehat d_i=(\prod_{j=1}^N d_j)/d_i$.
