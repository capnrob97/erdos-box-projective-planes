# The Lean proofs on prove2.me

[prove2.me](https://prove2.me) checked all 43 theorems again on its own computers, with the same version of Lean.
There each theorem has its own page, and they share one page of definitions. So the files there are packaged
differently and are not identical to the files here. The statements are the same.

## The main results

| Lean theorem | What it says |
|---|---|
| [`PlaneBox.exact_all`](https://prove2.me/theorems/9bb82642-36cf-5ad4-98cd-24a099da51ff) | Three layers on a projective plane: $F(3,n,n)=n^2+3n(q+1)$ |
| [`PlaneBox.not_two`](https://prove2.me/theorems/544a3665-3ebd-530c-8f28-116afe8528aa) | The three-layer formula fails for $q=2$ |
| [`PlaneBox.many_layers`](https://prove2.me/theorems/485f1a13-7b1c-5403-b493-5f0e155a1bdb) | Any number of layers: when the simple bound is exact on a $(q^2+q+1)\times(q^2+q)$ base |
| [`PlaneBox.many_layers_square`](https://prove2.me/theorems/019b3648-b6e4-5039-afda-111a63945b88) | Bounds for $a$ layers on a square base |
| [`PlaneBox.exact_four_57`](https://prove2.me/theorems/d83a6b77-1592-54c6-af6b-c9b855c69805) | Four layers on a projective plane of order $7$ |
| [`PlaneBox.exact_four_73`](https://prove2.me/theorems/4168a1b8-95c9-59c3-a20e-bf0f0af93454) | Four layers on a projective plane of order $8$ |
| [`PlaneBox.exact_four_91`](https://prove2.me/theorems/3c18112c-31f8-51ed-a41d-1cc8934171c0) | Four layers on a projective plane of order $9$ |
| [`PlaneBox.exact_four_133`](https://prove2.me/theorems/b67f1fd0-ba23-57a0-bb41-d3a3222ea065) | Four layers on a projective plane of order $11$ |
| [`PlaneBox.exact_four_183`](https://prove2.me/theorems/19148490-6437-5671-b7c8-56aba0ab43bd) | Four layers on a projective plane of order $13$ |
| [`PlaneBox.exact_five_183`](https://prove2.me/theorems/bf685fae-1434-55cb-aca7-9a0200c0d456) | Five layers on a projective plane of order $13$ |
| [`PlaneBox.exact_iff`](https://prove2.me/theorems/311e9dae-c0ad-5372-a204-0cdbfe075b8f) | The bound on a square base is exact if and only if the planes can be packed |

## The steps

| Lean theorem | What it says |
|---|---|
| [`PlaneBox.block_of_tables`](https://prove2.me/theorems/6fdefe0b-eefa-5e6d-a456-1e2655b02b1e) | From disjoint rectangle-free tables to a box-free block |
| [`PlaneBox.card_le_plane`](https://prove2.me/theorems/713a2a59-e060-567a-9c5f-267b490fd5e9) | The simple upper bound on a square base with $n=q^2+q+1$ |
| [`PlaneBox.card_le_tables`](https://prove2.me/theorems/79920755-1f14-521e-8a07-7e8a567e3396) | The simple upper bound for box-free sets |
| [`PlaneBox.card_singerSet`](https://prove2.me/theorems/62c7657e-9be9-5847-a05f-59934414b229) | The Singer set has $q+1$ members |
| [`PlaneBox.choose_le_of_exact`](https://prove2.me/theorems/e98cae2f-7993-5723-b273-1a0bda126c33) | A necessary condition: $\binom a2\le q$ |
| [`PlaneBox.distinctDiffs_affine`](https://prove2.me/theorems/680738af-c2f7-53e9-ad36-cc3cf9bc065a) | Multiplying and shifting keeps differences distinct |
| [`PlaneBox.mem_singerSet`](https://prove2.me/theorems/5476d9c4-f707-5c49-9ee1-cfa2637f689f) | Membership in the Singer set does not depend on the representative |
| [`PlaneBox.distinctDiffs_singerSet`](https://prove2.me/theorems/b156484b-b132-5e7a-bbd1-d56c48500607) | The Singer set has distinct differences |
| [`PlaneBox.exists_block`](https://prove2.me/theorems/95057d15-8c2c-5644-985e-489e2483aa88) | A box-free block with three layers from three disjoint sets |
| [`PlaneBox.isGreatest_of_sets`](https://prove2.me/theorems/1da96115-35ab-5975-a6f2-18f5d4cb8a2e) | Three disjoint difference sets give the exact value for three layers |
| [`PlaneBox.exact_273`](https://prove2.me/theorems/2b9edd3b-48c2-588b-8caa-48007f4ef3e4) | The three-layer formula for $q=16$ |
| [`PlaneBox.exact_31`](https://prove2.me/theorems/5f9d197b-78a0-56f5-bdd2-6b6b7364bbcb) | The three-layer formula for $q=5$ |
| [`PlaneBox.exact_57`](https://prove2.me/theorems/6a92442b-2086-5281-a524-94040b6cb097) | The three-layer formula for $q=7$ |
| [`PlaneBox.exact_73`](https://prove2.me/theorems/ba778ed5-832e-5c57-8374-11c110496f84) | The three-layer formula for $q=8$ |
| [`PlaneBox.exists_fields`](https://prove2.me/theorems/b562de96-4366-5412-a596-3bd48a844a6a) | Finite fields for the Singer construction |
| [`PlaneBox.exists_not_sum`](https://prove2.me/theorems/295d5f2b-ab8f-524b-b632-9f63b70f5362) | Two large sets have a sum that is not a sum of two members of $D$ |
| [`PlaneBox.many_empty_shifts`](https://prove2.me/theorems/58b868d8-5b00-528c-9714-3395d8cc0d52) | Many shifts of $tD$ miss $D$ |
| [`PlaneBox.exists_three_sets`](https://prove2.me/theorems/02a9fc18-db50-521c-a9c3-87144578bab2) | Three disjoint difference sets from one, if two multiples meet it rarely |
| [`PlaneBox.exact_even`](https://prove2.me/theorems/c6357434-6d3d-5366-b60d-bce9bd0aa2c9) | The three-layer formula for powers of two $q\ge32$ |
| [`PlaneBox.exact_odd`](https://prove2.me/theorems/0ac3fe0c-d467-5d1e-b517-50bb77291874) | The three-layer formula for odd prime powers $q\ge9$ |
| [`PlaneBox.exact_plane`](https://prove2.me/theorems/66965021-811f-5695-8f42-c0516b89cd79) | The three-layer formula for prime powers $q\ge5$ |
| [`PlaneBox.isGreatest_of_planes`](https://prove2.me/theorems/7c1fe2fa-d893-56c3-aebf-055004a46b0e) | Three disjoint planes give the exact value for three layers |
| [`PlaneBox.thick_card`](https://prove2.me/theorems/43506356-d1ec-5a9c-85d4-a0f4ebab969e) | The number of cells of the block built from disjoint tables |
| [`PlaneBox.exact_layers`](https://prove2.me/theorems/f45e369f-1cd6-51f6-8085-3598bf6401e3) | Disjoint tables of the size of a projective plane give the exact value |
| [`PlaneBox.exact_layers_of_sets`](https://prove2.me/theorems/117c5ba9-f417-5947-8459-068352e5e82a) | Disjoint difference sets give the exact value |
| [`PlaneBox.tables_of_block`](https://prove2.me/theorems/056846c4-843a-5cdc-bc05-8a2867cce747) | From a box-free block that attains the bound to disjoint tables |
| [`PlaneBox.room_of_block`](https://prove2.me/theorems/6049918e-5b7f-5bb8-b1b8-ead474fbbdfd) | If the simple bound is attained, the tables must fit |
| [`PlaneBox.strip_bound`](https://prove2.me/theorems/14c52fae-7639-5935-b255-421a576e6e64) | Rectangle-free sets in a $(q^2+q+1)\times(q^2+q)$ table |
| [`PlaneBox.strip_tables`](https://prove2.me/theorems/6da56158-2083-5590-8c00-25c10b177a04) | $q$ disjoint largest rectangle-free sets in a $(q^2+q+1)\times(q^2+q)$ table |
| [`PlaneBox.exact_iff_mul`](https://prove2.me/theorems/442c1dd1-e65f-519e-a7a6-9a1ac3ec8736) | The rule for many layers, written as $a(a-1)\le2q$ |
| [`PlaneBox.finitely_many_exceptions`](https://prove2.me/theorems/11a3ae41-0859-556d-9156-eefea655011b) | For every number of layers the formula has finitely many exceptions |
| [`PlaneBox.infinitely_many`](https://prove2.me/theorems/ebcd4946-2135-5fae-ad01-0a62b918ec0d) | For every number of layers the formula holds for infinitely many primes |
