# A modern approach to Poncelet's closure theorem

This project tries a modern approach to the Poncelet's closure theorem.

The statement of Poncelet's closure theorem is:

Let $A$ and $B$ be two plane conics. If it is possible to find, for a given $n > 2$,
one $n$-sided polygon that is simultaneously inscribed in $A$ (meaning that all of
its vertices lie on $A$) and circumscribed around $B$ (meaning that all of its edges
are tangent to $B$), then it is possible to find infinitely many of them.
Each point of $A$ or $B$ is a vertex or tangency (respectively) of one such polygon.

A proof sketch is as follows:

Consider a pair $(X, Y)$ where $X$ is a point on $A$ and $Y$ is a line tangent to B such
that $Y$ passes $X$. The set of all such pairs, $S$, is a projective variety. If we fix $X$,
there are two possible $Y$ for $(X, Y)$ on $S$, except that if $X$ is an intersection of
$A$ and $B$, in which case there is only one possible $Y$. Assuming $A$ and $B$ meet transversely,
there are 4 intersections. This shows the projection $S$ → $A$ is a degree 2 cover ramified
above 4 points, so $S$ is a elliptic curve. Letting $f$ be the $(X, Y) ↦ (X, Y')$ map, and
$g$ be the $(X, Y) ↦ (X', Y)$ map. Both are involutions on the elliptic curve $S$, so they have
the form $f(z) = p - z$ and $g(z) = q - z$ for some $p$ and $q$ on $S$ in terms of the group law
of the elliptic curve. There for the composition $g(f(z)) = q - p + z$ is a translation on $S$.
The condition that there exists an $n$-sided polygon that is simultaneously inscribed in $A$
and circumscribed around $B$ is equivalent to say $q - p$ is a $n$-torsion point, so the
$n$-iteration of $g(f(z))$ is the identity function.
