# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eventual periodicity of payoff discrepancies in self-interest subtraction games

## Original statement

    Let $S$ be a finite nonempty set of positive integers. Starting with a single heap of size $h\in\mathbb{N}_0$, two players alternate, each removing a legal amount $s\in S$ with $s\le h$ from the current heap and adding that amount to their own total. Play ends when there is no legal move, and each player's payoff is their own total.
    
    Each player fixes one tie-breaking convention for the whole game. Both maximize their own payoff under backward induction. When several moves give the same maximal personal payoff, a friendly player maximizes the other player's payoff and an antagonistic player minimizes it. Let $\mathcal{T}=\{\mathrm{FvF},\mathrm{FvA},\mathrm{AvF},\mathrm{AvA}\}$ be the four settings, with the first letter giving the starting player's convention. Write $o_X(h)$ for the ordered pair of pure subgame-perfect equilibrium payoffs under $X$, with the starting player's payoff first. For $X,Y\in\mathcal{T}$, put $\Delta_{X,Y}(h)=o_Y(h)-o_X(h)$, where subtraction is coordinatewise in $\mathbb{Z}^2$.
    
    For every such $S$ and every $X,Y\in\mathcal{T}$, does there exist $H\in\mathbb{N}_0$ such that
    $$
    \Delta_{X,Y}(h+2\max S)=\Delta_{X,Y}(h)\qquad\text{for every }h\in\mathbb{N}_0\text{ with }h\ge H?
    $$
    The shift $2\max S$ is required to be a period on this tail. A smaller period may also exist.

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, and Divya Murali, Tie-breaking in self interest cumulative subtraction games, arXiv version two, 2026. Section Six, Problem Two, page twelve.

## Definitions and assumptions

    The same set $S$ is used by both players. At a heap with no legal move the continuation outcome is $(0,0)$. Let $d(X)$ be the setting obtained by swapping the two entries of $X$. If $o_{d(X)}(h-s)=(a,b)$ after a legal removal $s$, the candidate payoff pair at heap $h$ is $(s+b,a)$. Select the largest first coordinate, and among candidates attaining it select the largest or smallest second coordinate according to the current player's fixed convention.
