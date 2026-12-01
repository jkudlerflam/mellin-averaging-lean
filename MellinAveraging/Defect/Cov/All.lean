import MellinAveraging.Defect.Cov.Literature
import MellinAveraging.Defect.Cov.SupBounds
import MellinAveraging.Defect.Cov.Truncation
import MellinAveraging.Defect.Cov.Connected
import MellinAveraging.Defect.Cov.Identities
import MellinAveraging.Defect.Cov.FarBound
import MellinAveraging.Defect.Cov.KMu
import MellinAveraging.Defect.Cov.Assembly
import MellinAveraging.Defect.Cov.Traces
import MellinAveraging.Defect.Cov.FarGUE
import MellinAveraging.Defect.Cov.Final
import MellinAveraging.Defect.Cov.Consumer

/-!
# §6 covariance inputs (eq. (6.10)): index

* `Literature`: `JohanssonNordenstamGUEMinors4` (cited: JN 2006 Thm 1.3 / Forrester–Nagao 2011
  §4.2), `CornerQuadLaw` (four-corner array model).
* `Final.hcov₂_of_JN`, `Final.productCov_of_JN` (`μ > 0`), `Consumer.hcov₂_of_JN'`,
  `Consumer.productCov_of_JN'` (`μ ≥ 0`), `Consumer.gueInputsRate_product`,
  `Consumer.defect_genus_from_GUE_of_JN`.
-/
