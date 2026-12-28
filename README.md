# Counterexamples to the Kneser–Tits conjecture in type E8 and vanishing of exceptional Whitehead groups

Qian Peng (corresponding author) and Peiwei Wu  
qianpeng@student.unimelb.edu.au

For a simply connected, absolutely almost simple, isotropic group $G$ over $k$, the Whitehead group $W(G,k)$ measures whether the rational points of unipotent radicals of proper parabolics generate $G(k)$. The two rank-one indices of $E_8$ give different obstructions to generation.

## Results

- In characteristic different from two, Theorem A identifies $W(G,k)$ for $E_{8,1}^{91}$ with the similarity factors of a fourteen-dimensional form in $I^3$ modulo squares and hyperbolizing norms. It vanishes when $\operatorname{char} k\ne 2$ and $\operatorname{cd}_2 k\le 3$. Over finitely generated extensions of $\mathbb C$ of transcendence degree $4+2r$ it can contain $(\mathbb Z/2)^r$. A directed union gives infinite rank.
- Theorem B proves vanishing for ${}^2E_{6,1}^{35}$ and $E_{7,1}^{48}$ over all fields.
- Theorem C proves vanishing for $E_{7,1}^{66}$ when $\operatorname{char} k\ne 2$ and $\operatorname{cd}_2 k\le 3$.
- Theorem D identifies $W(G,k)$ for $E_{8,1}^{133}$ with the adjoint $E_7$ quotient by $R$-equivalence. Under the hypotheses of Theorem C the simply connected kernel maps onto this group. Whether its image is always trivial in this range remains open here.
- Theorem E detects $r$ independent square classes in a quotient of $W(G,k)$ for $E_{8,1}^{133}$ in transcendence degree $5+8r$ over $\mathbb C$. The quotient can also have infinite dimension. No splitting is asserted.
- Section 10.3 proves vanishing for all isotropic exceptional indices in characteristic two if $[k:k^2]\le 2$. For $[k:k^2]=4$ it excludes $E_{8,1}^{91}$ and establishes surjectivity from the simply connected anisotropic kernel for $E_{8,1}^{133}$.

## Manuscript and checks

The self-contained LaTeX source is `main.tex`. Run `tectonic main.tex` to build `main.pdf`. The bibliography is included in the source.

Run the companion computations with Python 3.8 or later from this directory.

```sh
OMP_NUM_THREADS=1 python3 -I -B verify.py
```

The program uses the standard library and requires enabled assertions. It checks root and weight lattices, the index tables, norm identities, bounded ramification cases, finite and local field examples, split coordinate identities, complementary Pfaffians and characteristic-two dimension counts. The proofs over arbitrary fields and the nonvanishing arguments are in the manuscript. The computations do not constitute a formal verification of Theorems A–E.

Run `shasum -a 256 -c SHA256SUMS.txt` to check the six listed files.

Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
