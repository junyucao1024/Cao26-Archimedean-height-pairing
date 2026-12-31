# Dependencies and licences

The [file inventory](sources.json) records the upstream and local file hashes for the 2,369 Lean files in [vendor](../vendor). The [Lake manifest](../lake-manifest.json) pins the other packages. The [Lake source list](lake/SOURCE.txt) links to their revisions.

| Library | Attribution and licence |
| --- | --- |
| CalabiYau and Comparator | [Source and modifications](calabiyau/SOURCE.txt) · [Licence](calabiyau/LICENSE) · [Notice](calabiyau/NOTICE) |
| differential-geometry | [Source](calabiyau/licenses/differential-geometry/SOURCE.txt) · [Licence](calabiyau/licenses/differential-geometry/LICENSE) · [Notice](calabiyau/licenses/differential-geometry/NOTICE) |
| DeGiorgi | [Source](calabiyau/licenses/DeGiorgi/SOURCE.txt) · [Licence](calabiyau/licenses/DeGiorgi/LICENSE) · [Modifications](calabiyau/licenses/DeGiorgi/MODIFICATIONS.md) |
| CoarseGraining | [Source](coarse-graining/SOURCE.txt) · [Licence](coarse-graining/LICENSE) · [Citation](coarse-graining/CITATION.cff) |
| Hironaka | [Source](hironaka/SOURCE.txt) · [Licence](hironaka/LICENSE) |
| OAI | [Source](openai-math/SOURCE.txt) · [Licence](openai-math/LICENSE) |
| PshLines | [Source](pshd-lean/SOURCE.txt) · [Licence](pshd-lean/LICENSE) |
| TauCeti sphere charts | [Extracts and modifications](tauceti/SOURCE.txt) · [Licence](tauceti/LICENSE) |

The TauCeti extracts in [Sphere.lean](../ArchimedeanHeightPairing/Fibration/Sphere.lean) and [Challenge.lean](../Challenge.lean) carry their own attribution.

Run `python3 scripts/sources.py --packages` after fetching the Lake dependencies to check the inventory and revisions. Run `python3 scripts/notices.py` to verify modification notices, the sphere chart source and the Lake licence files.
