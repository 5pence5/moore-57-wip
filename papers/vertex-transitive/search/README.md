# Primitive groups

`primitive_groups.g` lists the almost simple primitive groups used in Section 6 of the paper. Run `gap -q primitive_groups.g` with the PrimGrp package installed. It takes under a minute. We ran it with the version of GAP in Debian.

`small_cases.g` does the same for the two graphs in Theorem 7.3. It prints nothing for 1,276 vertices and the alternating and symmetric groups on 37 points for 3,404.

`simple_groups.py` goes through the order formulas for simple groups of Lie type and prints those whose order divides 2^12·3^5·5·7·11·17·41, for Section 8.3. Some groups appear under more than one name.
