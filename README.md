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
- In characteristic two, vanishing for all isotropic exceptional indices when $[k:k^2]\le 2$ follows from [Česnavičius, §4.4, Proposition 5.8 and Theorem 7.1(iii)](https://arxiv.org/abs/2611.27803v1). Section 10.3 includes a direct proof. At $[k:k^2]=4$ it goes further by excluding $E_{8,1}^{91}$ and proving surjectivity of $M(k)/R\to W(G,k)$ for $E_{8,1}^{133}$. Vanishing of that image and the half-spin case remain open here at degree four.

The proofs are independent of the 2025–2026 preprints cited for comparison. Section 8.2 proves the transfer formula (12) directly in integral Milnor $K$-theory and uses [Rost's biquaternion theorem as recorded by Merkurjev, Theorem 4](https://doi.org/10.1090/pspum/058.1/1327281) at index four.

## Manuscript and checks

The self-contained LaTeX source is `main.tex`. Run `tectonic main.tex` to build `main.pdf`. The bibliography is included in the source.

Run the companion computations with Python 3.8 or later from this directory.

```sh
OMP_NUM_THREADS=1 python3 -I -B verify.py
```

The program uses the standard library and requires enabled assertions. It checks root and weight computations against the 24 listed isotropic rows, finite norm identities, 512 residue maps, 75,500 bounded ramification cases, and selected split coordinate and characteristic-two identities.

- The odd-prime Hilbert tests use smooth residue solutions modulo $p$, dividing the ramified equation by $p$ when needed. The dyadic test uses primitive solutions modulo 32.
- For $f=z^m$ and $g=z-c$ the common pole at infinity limits the test to the sign in a norm ratio. A second example uses disjoint divisors with $g=(z-c)/(z-5)$.
- The character loop runs 3,248 iterations. After identifying ambient characters with the same restriction for a fixed stabilizer, complement and plane, there are 1,239 distinct cases. A separate loop checks 3,584 possible losses of a value class.
- The six invertible matrix examples check 420 complementary Pfaffian identities in the twisted equations with $u=\prod_i z_i$.

The manuscript proves the moving argument, Galois descent, anisotropy and independence of the norm classes. The finite tests do not formally verify the theorems.

Licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
