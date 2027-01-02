# Primitive groups

`primitive_groups.g` lists the almost simple primitive groups used in Section 6 of the paper. Run `gap -q primitive_groups.g` with the PrimGrp package installed. It takes under a minute. We ran it with the version of GAP in Debian.

`small_cases.g` does the same for the two graphs in Theorem 7.3. It prints nothing for 1,276 vertices and the alternating and symmetric groups on 37 points for 3,404.

`simple_groups.py` goes through the order formulas for simple groups of Lie type and prints those whose order divides 2^12·3^5·5·7·11·17·41, for Section 8.3. Some groups appear under more than one name.

`all_groups.cpp` is for the last statement of Theorem 7.4. Compile it with `g++ -O2 -o all_groups all_groups.cpp` and run `./all_groups 3 100000`. It lists the pairs of t and q0 that pass the test of Lemma 7.8, with a margin of two. Up to t = 20,000 it takes about a second. The range up to 100,000 takes longer and can be split into parts. There are five pairs, all with t at most 87. `python3 families.py` compares them with the families of simple groups of Lie type and prints an empty list for each of the five.
