# Verified Comparator Network Records (`records/`)

This directory contains **only new records discovered by `sortforge`**, each formally verified over its full `2^N` binary input space (`ClusterGroup64` enumeration, exhaustive SWAR evaluation, CaDiCaL Tseitin UNSAT certificate, or Lean 4 compositional proof).

- [`sorting/`](sorting/) — **49** sorting records and merge kernels (`Sort_58..61` and constructive `Sort_100..1024`), including Coupled Young-Corner Quarter-Split **`Sort_256 = 3,639` (`D = 41`)** beating Van Voorhis (1974)'s `3,651`, `Sort_224 = 3,111`, `Sort_512 = 9,327`, `Sort_761 = 16,104`, and `Sort_1024 = 23,093` (see [`sorting/README.md`](sorting/README.md)).
- [`median/`](median/) — **34** strictly nondominated median selection records (`Median_29..64`), independently verified and archived in [Bert Dobbelaere's sorting network list](https://bertdobbelaere.github.io/sorting_networks.html) (see [`median/README.md`](median/README.md)).

Known classical reference networks and search baselines (`optimal_sort/`, `baselines/`) live in [`data/`](../data/). Experimental hardware- and protocol-constrained circuit catalogs live in [`experimental/README.md`](../experimental/README.md).
