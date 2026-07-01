################################################################################
################################################################################
################################################################################
##
## Name: HAMMER
##       High-dimensional fActor-analytic representation Modeling and MEtRics
##
## Author: Carel F.W. Peeters
##         Mathematical & Statistical Methods group - Biometris
##         Wageningen University & Research
##         Wageningen, the Netherlands
##         carel.peeters@wur.nl
##
## Code files: HAMMER-package.R >> Package overview, data, and imports
##             HAMMER.R         >> master file/core module
##
## Publications:
##   [1] Peeters, C.F.W. (2026).
##       "Perspectives on latent factor indeterminacy and its implications
##       for data representation", arXiv.
##
################################################################################
################################################################################
################################################################################


################################################################################
################################################################################
##------------------------------------------------------------------------------
##
## Module A: HAMMER Core
##
##------------------------------------------------------------------------------
################################################################################
################################################################################

##------------------------------------------------------------------------------
##
## Hidden support functions
##
##------------------------------------------------------------------------------

.trace <- function(M){
  ##############################################################################
  # - Internal function to compute the trace of a matrix
  # - Faster support function (as opposed to 'matrix.trace') when input M is
  #   already forced to 'matrix'
  # - M > matrix input
  ##############################################################################

  return(sum(diag(M)))
}



##------------------------------------------------------------------------------
##
## Dimension selection
##
##------------------------------------------------------------------------------

#' Selection of the latent dimension
#'
#' Function for estimating the number of latent factors in high-dimensional
#' data.
#'
#' Under our model the first \eqn{m} eigenvalues will grow without bound while
#' the trailing \eqn{p - m} eigenvalues remain bounded as the number of
#' features grows. Let \eqn{\mathbf{\Sigma}} denote a generic second-moment
#' matrix (correlation matrix or any scaling thereoff, such as the covariance
#' matrix). More specifically then, from the population perspective
#' \deqn{
#'  \mathbf{\Psi}^{-1/2}\mathbf{\Sigma}\mathbf{\Psi}^{-1/2},
#' }
#' has \eqn{m} eigenvalues equaling \eqn{\infty} and \eqn{p - m} eigenvalues
#' equaling \eqn{1} as the number of features grows to infinity. One wants to
#' exploit this eigenconcentration to select the number of latent factors
#' \eqn{m} in an empirical setting. As one will not know \eqn{\mathbf{\Psi}}
#' and as the latent dimension is needed for its estimation, one usually uses a
#' very conservative a priori estimate.
#' A conservative estimate can be based on the assumption that all variance is
#' error variance (a sort of null model):  \eqn{\hat{\mathbf{\Psi}} =
#' \mathrm{diag}\big[\mathtt{var}(\mathbf{X})\big]},
#' where \eqn{\mathtt{var}} represents the computational operation
#' retrieving the vector of column variances of the input matrix and where
#' \eqn{\mathbf{X}} is our (mean-centered) data matrix of interest.
#' This approach is scale-equivariant in the sense that it leads to assessing
#' the empirical eigenconcentration of the sample correlation matrix.
#'
#' It is well-known that sample eigenvalues are distorted. Nevertheless, when
#' the model holds and the number of features is high, eigenconcentration
#' can be observed. We then provide several methods for eigenvalue thresholding
#' of \eqn{\hat{\mathbf{\Psi}}^{-1/2}\hat{\mathbf{\Sigma}}
#' \hat{\mathbf{\Psi}}^{-1/2}}:
#' \itemize{
#'   \item Thresholding using the Marchenko-Pastur law
#'   (\code{method = "MP"}). The eigenvalues of an
#'   iso-tropic covariance matrix stemming from \eqn{n} observations of
#'   \eqn{p-}dimensional centered variables follow the
#'   Marchenko-Pastur probability density function. This distribution is
#'   strictly supported on the interval \eqn{[\sigma^2(1 - \sqrt{p/n})^2,
#'   \sigma^2(1 + \sqrt{p/n})^2]} (Marchenko and Pastur, 1967). When
#'   \eqn{p > n} this spectrum includes a point-mass at zero. This model is,
#'   in a sense, a null-model. Representing a factor model that carries no
#'   common variance (signal) and consists solely of (isotropic) error variance
#'   (noise). The decision rule is then to consider any eigenvalue that exceeds
#'   \eqn{\sigma^2(1 + \sqrt{p/n})^2} to represent signal and all eigenvalues
#'   below \eqn{\sigma^2(1 + \sqrt{p/n})^2} to represent
#'   noise. We use the average variance of the variables as the estimate
#'   \eqn{\hat{\sigma}^2} of \eqn{\sigma^2}. When the data are scaled by
#'   \eqn{\hat{\mathbf{\Psi}}^{-1/2} =
#'   \mathrm{diag}\big[\mathtt{var}(\mathbf{X})^{\odot(-1/2)}\big]}
#'   this naturally defers to \eqn{1}. The (theoretical) justification of this
#'   procedure comes from the Baik–Ben Arous–Péché phase transition
#'   (Baik, Ben Arous, and Péché, 2005) in which
#'   sufficiently strong factors tend to have sample eigenvalues that
#'   separate from the bulk of weak factors that remain buried
#'   inside the noise spectrum. Let \eqn{e_{j'}} be the \eqn{j'}th eigenvalue
#'   of \eqn{\hat{\mathbf{\Psi}}^{-1/2}\hat{\mathbf{\Sigma}}
#'   \hat{\mathbf{\Psi}}^{-1/2}} stemming from the centered and scaled
#'   matrix \eqn{\mathbf{X}\hat{\mathbf{\Psi}}^{-1/2}
#'   \in \mathbb{R}^{n \times p}}, with \eqn{j' = 1,
#'   \ldots,} \code{maxdim}.
#'   The choice \eqn{\tilde{m}} of \eqn{m} is then
#'   made as:
#'   \deqn{
#'    \tilde{m} = \mathrm{card}\Big\{j' ~|~ e_{j'} >
#'    \hat{\sigma}^2\big(1 + \sqrt{p/n}\big)^2\Big\}.
#'   }
#'   \item Thresholding using the eigen ratio (\code{method = "eigenratio"}).
#'   Extending the reasoning regarding
#'   eigenconcentration due to an underlying factor model one expects the
#'   following: ratios of consecutive noise-eigenvalues are close to one, ratios
#'   of consecutive signal-eigenvalues are moderate, but a transition-ratio (of
#'   a signal-eigenvalue over a noise-eigenvalue) will be large. This reasoning
#'   was used by Ahn and Horenstein (2013) to propose choosing
#'   \eqn{\tilde{m}} of \eqn{m} as:
#'   \deqn{
#'    \tilde{m} = \arg\max_{j'} \frac{e_{j'}}{e_{j'+ 1}},
#'   }
#'   with again \eqn{j' = 1,\ldots,} \code{maxdim}.
#'   \item Thresholding using a growth ratio (\code{method = "growthratio"}).
#'   We can extend the reasoning above
#'   to collapse in the sequence of eigengaps. At the transition of signal to
#'   noise the corresponding eigengap will be large relative to succeeding
#'   eigengaps. One would then choose \eqn{\tilde{m}} of \eqn{m} as:
#'   \deqn{
#'    \tilde{m} = \arg\max_{j'} \frac{e_{j'} - e_{j' + 1}}
#'    {e_{j'+ 1} - e_{j'+ 2}},
#'   }
#'   with again \eqn{j' = 1,\ldots,} \code{maxdim}.
#'   \item Thresholding using the mean eigenvalue (\code{method = "meansignal"}).
#'   In some applications one
#'   could desire to retain more factors (to maximize, for example, the retained
#'   variance in the latent projection). A simple method would then be to retain
#'   those dimensions whose eigenvalue exceeds the mean eigenvalue. Under our
#'   scaling, the mean eigenvalue
#'   is \eqn{1} and the method then concurs with the classic Guttman-Kaiser rule
#'   from the Psychometric literature (Kaiser, 1970).
#'   When \code{factor} is larger than 1 one retains those dimensions whose
#'   eigenvalue exceeds \eqn{1/}\code{factor}. This concurs with using the less
#'   conservative a priori estimate \eqn{\hat{\mathbf{\Psi}} =
#'   \mathrm{diag}\big[\mathtt{var}(\mathbf{X})\big]/}\code{factor}.
#' }
#'
#' Note that the implementation is efficient due to
#' using the implicitly restarted Lanczos bidiagonalization method
#' (Baglama and Reichel, 2005) on a
#' scaled version of the input matrix \code{X} to obtain
#' (through the right-singular pairs) the top \code{maxdim} eigenpairs of
#' \eqn{\hat{\mathbf{\Psi}}^{-1/2}\hat{\mathbf{\Sigma}}\hat{\mathbf{\Psi}}^{-1/2}}.
#' Operating on (scalings of) \code{X} instead of directly on
#' \eqn{\hat{\mathbf{\Psi}}^{-1/2}\hat{\mathbf{\Sigma}}\hat{\mathbf{\Psi}}^{-1/2}}
#' lowers the computational complexity
#' from quadratic in \eqn{p} to linear in \eqn{p} and avoids direct computation
#' and storage of \eqn{\hat{\mathbf{\Sigma}}}.
#'
#' @param X Centered (possibly standardized) data \code{matrix}.
#' @param maxdim A \code{numeric} or \code{integer} indicating the maximum
#' considered dimension of the latent factor.
#' @param method A \code{character} indicating the type of method to be
#' used. Must be one of: "MP", "eigenratio", "growthratio", "meansignal".
#' @param factor A \code{numeric} or \code{integer} indicating the scaling
#' factor to be used in the "meansignal" method.
#' @param verbose A \code{logical} indicating if output should be printed
#' on screen.
#' @return The function returns an \code{integer} indicating the estimated
#' dimension under the chosen method.
#' When \code{verbose = TRUE} additional information is printed on-screen.
#' @note Note that the input argument \code{X} is assumed to be centered.
#' The data matrix may also be scaled. Hence, at least center the data matrix
#' before feeding it to the function.
#'
#' The intrinsic latent dimension of the standardized data equals, under
#' the model considered, the intrinsic latent dimension of any scaling of
#' that data.
#'
#' The retained factors should all have eigenvalues exceeding 1. This condition
#' is trivially satisfied for the implemented metrics when the model
#' approximately holds and the number of features grows very large.
#'
#' If the function returns an integer equal to argument \code{maxdim} one has
#' possibly set said argument too low. It is then wise to increase this
#' argument and rerun the procedure.
#' @author Carel F.W. Peeters <carel.peeters@@wur.nl>
#' @seealso \code{\link{HAMMER.estimate}}
#' @references Baglama, J. and Reichel, L. (2005). Augmented implicitly
#' restarted Lanczos bidiagonalization methods.
#' SIAM Journal on Scientific Computing, 27: 19–42.
#'
#' Baik, J, Ben Arous, B, and Péché, S. (2005).
#' Phase transition of the largest eigenvalue for nonnull complex sample
#' covariance matrices. Annals of Probability, 33: 1643–1697.
#'
#' Kaiser, H.F. (1970). A second-generation little jiffy.
#' Psychometrika, 35: 401–415.
#'
#' Marchenko, V.A. and Pastur, L.A. (1967)
#' The distribution of eigenvalues in certain sets of random matrices.
#' Matematicheskii Sbornik, 72: 507–536.
#'
#' Peeters, C.F.W. (2026).
#' Perspectives on Latent factor Indeterminacy and its Implications for
#' Data Representation. arXiv:2606.28854 \[stat.ML\].
#' \doi{10.48550/arXiv.2606.28854}
#'
#' @examples
#'
#' ## Obtain some high-dimensional data
#' ## In this case the packaged example data
#' data(ADMdata)
#' X = scale(ADmbolites)
#'
#' ## Select dimension
#' HAMMER.dimension(X, maxdim = 20, method = "MP")
#'
#' @export
HAMMER.dimension <- function(X, maxdim, method = "MP", factor = 1,
                             verbose = TRUE){
  ##############################################################################
  # Function supporting selection of the latent dimension
  # X       > Centered (and possibly standardized) data matrix
  # maxdim  > Maximum considered dimension of latent factor
  # method  > Character indicating the method to be employed
  # factor  > A scaling factor for the "meansignal" method
  # verbose > A logical indicating if output should be printed on screen
  #
  # Notes:
  # - Considers metrics based on eigenconcentration or eigen evaluation
  # - The implementation is geared towards p >> n data
  # - The methods can be employed to centered as well as scaled data
  # - Truncated eigenvalues swiftly obtained through truncated SVD based on
  #   implicitly restarted Lanczos method with bidiagonalization
  # - The intrinsic latent dimension of the standardized data equals, under
  #   the model considered, the intrinsic latent dimension of any scaling of
  #   that data. The metrics themselves are, however, sensitive to scaling
  # - In future more selection methods will be added as well as graphing options
  ##############################################################################

  # Dependencies:
  # require("RSpectra")
  # require("stats")

  # Preliminaries for checks
  p     <- ncol(X)
  n     <- nrow(X)
  mmax  <- floor((2*p + 1 - sqrt(8*p + 1))/2)
  mmax2 <- n - 2
  these <- c("MP", "eigenratio", "meansignal", "growthratio")

  # Checks
  if (!is.matrix(X)){
    stop("Input (X) should be a matrix")
  }
  if (!inherits(maxdim, "numeric") & !inherits(maxdim, "integer")){
    stop("Input (maxdim) is of wrong class")
  }
  if (length(maxdim) != 1){
    stop("Length input (maxdim) must be one")
  }
  if (maxdim < 1){
    stop("Input (maxdim) cannot be lower than 1")
  }
  if (maxdim > mmax){
    stop("Input (maxdim) is too high")
  }
  if (!inherits(method, "character")){
    stop("Input (method) is of wrong class")
  }
  if (length(method) != 1){
    stop("Length input (method) must be one")
  }
  if (!(method %in% these)){
    stop("method should be one of: ", paste(these, collapse = ", "))
  }
  if (p > n & method == "eigenratio" & maxdim > mmax2){
    stop("For chosen method argument maxdim is too high:
         should be (much) smaller than sample size - 2")
  }
  if (p > n & method == "growthratio" & maxdim > (mmax2 - 1)){
    stop("For chosen method argument maxdim is too high:
         should be (much) smaller than sample size - 3")
  }
  if (!inherits(factor, "numeric") & !inherits(factor, "integer")){
    stop("Input (factor) is of wrong class")
  }
  if (length(factor) != 1){
    stop("Length input (factor) must be one")
  }
  if (factor < 1){
    stop("Input (factor) must be larger or equal to 1")
  }

  # Prepare scaled data
  nsq    <- 1/sqrt(n - 1)
  Psi    <- apply(X, 2, var)
  psisq  <- sqrt(Psi)
  psisqi <- 1/psisq
  Xnsq   <- X * rep(psisqi, each = nrow(X)) * nsq
  OPTS   <- list(retvec = TRUE, maxitr = 1000000)

  # Obtain eigenmetrics
  if (method == "eigenratio"){
    SD <- svds(Xnsq, k = (maxdim + 1), nu = 0, nv = 0, opts = OPTS)
    EV <- SD$d^2
    er <- EV[1:(maxdim)]/EV[2:(maxdim + 1)]
    m  <- which.max(er)
  }
  if (method == "growthratio"){
    SD <- svds(Xnsq, k = (maxdim + 2), nu = 0, nv = 0, opts = OPTS)
    EV <- SD$d^2
    di <- EV[1:maxdim] - EV[2:(maxdim + 1)]
    d2 <- EV[2:(maxdim + 1)] - EV[3:(maxdim + 2)]
    gr <- di/d2
    m  <- which.max(gr)
  }
  if (method == "MP"){
    SD  <- svds(Xnsq, k = maxdim, nu = 0, nv = 0, opts = OPTS)
    EV  <- SD$d^2
    sig <- mean(apply(Xnsq*1/nsq, 2, var))
    MP  <- sig*(1 + sqrt(p/n))^2
    m   <- length(which(EV > MP))
  }
  if (method == "meansignal"){
    SD  <- svds(Xnsq, k = maxdim, nu = 0, nv = 0, opts = OPTS)
    EV  <- SD$d^2
    sig <- mean(apply(Xnsq*1/nsq, 2, var))/factor
    m   <- length(which(EV > sig))
  }

  if (verbose){
    cat("Information on dimension selection:\n")
    cat("----------------------------------------\n")
    cat("           Chosen method : ", method, "\n", sep="")
    cat("nr. of latent dimensions : ", m, "\n", sep="")
    cat("----------------------------------------\n")
  }

  ## return
  return(m)
}



##------------------------------------------------------------------------------
##
## Factor analytic parameter learning
##
##------------------------------------------------------------------------------

#' Factor analytic parameter learning for high-dimensional data
#'
#' Function that performs high-dimensional factor analytic parameter
#' learning. That is, it estimates the parameter matrices of the
#' generic factor model given in the package description above.
#'
#' The function is based on a fixed-point iteration algorithm build around a set
#' of canonical estimating equations. The canonical estimating equations
#' represent the factor model in the canonical orthogonal reflection.
#' \bold{The computational complexity of the procedure is linear in the number of
#' features/variables}. It achieves this low complexity by using the
#' implicitly restarted Lanczos bidiagonalization method on a scaled version
#' of the input matrix \code{X} to obtain (through the right-singular pairs)
#' the top m eigenpairs of the focal error-variance whitened covariance matrix.
#' The procedure then delivers a very swift implementation of canonical
#' factor analysis suited for \eqn{p > n} data. In fact, the procedure is very
#' suited for situations in which \eqn{p \gg n - 1 > m}.
#' The procedure is scale-equivariant, implying that the estimates resulting
#' from the standardized data differ from the estimates resulting from a scaling
#' of the standardized data only by the scaling factors.
#' The procedure is also distribution-free.
#'
#' Simple structure rotations can be employed to enhance the interpretability
#' of the loadings (and thus the latent factors). Simple structure rotations
#' are geared towards approximately sparse solutions. If
#' \code{rotation = "orthogonal"}, the Varimax criterion (Kaiser, 1958) for
#' orthogonal simple structure rotation is employed. If
#' \code{rotation = "oblique"}, the Promax criterion (Hendrickson and White,
#' 1964) for oblique simple structure is employed.
#' The default is no rotation, giving the canonical parameter solution.
#'
#' Further details can be found in Peeters (2026), especially Section 3.3.
#'
#' @param X Centered (possibly standardized) data \code{matrix}.
#' @param m A \code{numeric} scalar giving the dimension of the latent factor.
#' @param pinit A \code{numeric} scalar indicating the initializing (scale)
#' value for the uniquenesses (error variances).
#' @param ccrit A \code{numeric} scalar indicating the convergence criterion.
#' @param rotation A \code{character} indicating the type of rotation to be
#' used. Must be one of: "none", "orthogonal", "oblique".
#' @return The function returns a list object of the \code{HAMMER} class:
#' \item{Lambda}{A \code{matrix} representing the possibly rotated
#' loadings/weights.}
#' \item{Psi}{A \code{numeric} vector containing the uniquenesses (error
#' variances).}
#' \item{Phi}{A \code{matrix} representing the correlations between the latent
#' factors.}
#' \item{rotmatrix}{A \code{matrix} representing the rotation matrix.}
#' \item{data}{A \code{matrix} containing the input matrix X.}
#' @note Note that the input argument \code{X} is assumed to be centered.
#' The data matrix may also be scaled. Hence, at least center the data matrix
#' before feeding it to the function.
#'
#' Also note that the orthogonal Varimax rotation criterion is implemented with
#' normalization. Hence, it is scale-equivariant. That means that running the
#' algorithm with no rotation or with orthogonal rotation implies
#' scale-equivariance. The oblique Promax rotation criterion is not
#' scale-equivariant. Hence, using the oblique rotation implies that the
#' obliquely rotated loadings are not scale-equivariant.
#'
#' The dimension \eqn{m} of the latent factor can be determined with the help of
#' the \code{HAMMER.dimension} function.
#' @author Carel F.W. Peeters <carel.peeters@@wur.nl>
#' @seealso \code{\link{HAMMER.dimension}}, \code{\link{HAMMER.score}}
#' @references Hendrickson, A. E. and White, P. O. (1964). PROMAX: A quick
#' method for rotation to oblique simple structure. British Journal of
#' Mathematical & Statistical Psychology, 17: 65–70.
#'
#' Kaiser, H. F. (1958). The Varimax criterion for analytic rotation
#' in factor analysis. Psychometrika, 23: 187–200.
#'
#' Peeters, C.F.W. (2026).
#' Perspectives on Latent factor Indeterminacy and its Implications for
#' Data Representation. arXiv:2606.28854 \[stat.ML\].
#' \doi{10.48550/arXiv.2606.28854}
#'
#' @examples
#'
#' ## Obtain some high-dimensional data
#' ## In this case the packaged example data
#' data(ADMdata)
#' X = scale(ADmbolites)
#'
#' ## Select dimension
#' fdim <- HAMMER.dimension(X, maxdim = 20, method = "MP")
#'
#' ## Run estimation algorithm with selected dimension
#' HAMMER.estimate(X, m = fdim)
#'
#' @export
HAMMER.estimate <- function(X, m, pinit = .1, ccrit = .0001, rotation = "none"){
  ##############################################################################
  # Function performing canonical factor analysis for very high-dimensional data
  # X        > Centered (and possibly standardized) data matrix
  # m        > Dimension of latent factor
  # pinit    > Numeric scalar indicating the initializing (scale) value for the
  #            uniquenesses (error variances)
  # ccrit    > Numeric scalar indicating the convergence criterion
  # rotation > Character specifying the rotation: either "none", "orthogonal",
  #            or "oblique"
  #
  # Notes:
  # - Input data matrix MUST be centered and MAY be standardized
  # - The general starting value for the error variances is a fraction of the
  #   diagonal elements of the sample covariance matrix. Note that these values
  #   can be obtained without explicitely calculating and storing the complete
  #   covariance matrix
  # - Input m cannot exceed the Ledermann-bound theoretically
  # - Input m cannot exceed the sample size - 1 empirically when p > n
  # - Simple structure rotations are employed. Simple structure rotations are
  #   geared towards approximately sparse solutions. If rotation = "orthogonal",
  #   the Varimax criterion for orthogonal simple structure rotation is employed.
  #   If rotation = "oblique", the Promax criterion for oblique simple structure
  #   is employed. Default is no rotation, giving the canonical parameter
  #   solution.
  # - The Varimax rotation is employed with normalization, making it scale-
  #   equivariant. Promax rotation is not scale-equivariant
  #
  # - The computational complexity of the procedure is linear in the number of
  #   features/variables
  # - It achieves this low complexity by using implicitly restarted Lanczos
  #   bidiagonalization on a scaled version of the input matrix X to obtain
  #   (through the right-singular pairs) the top m eigenpairs of the focal
  #   error-variance whitened covariance matrix
  # - The procedure then delivers a very swift implementation of canonical
  #   factor analysis suited for p >> n data (requiring only that
  #   p >> n - 1 > m)
  # - The estimation itself is scale-equivariant
  ##############################################################################

  # Dependencies:
  # require("RSpectra")
  # require("stats")

  # Preliminaries for checks
  p     <- ncol(X)
  mmax  <- floor((2*p + 1 - sqrt(8*p + 1))/2)
  mmax2 <- nrow(X) - 1

  # Checks
  if (!is.matrix(X)){
    stop("Input (X) should be a matrix")
  }
  if (!inherits(m, "numeric") & !inherits(m, "integer")){
    stop("Input (m) is of wrong class")
  }
  if (length(m) != 1){
    stop("Length input (m) must be one")
  }
  if (m < 1){
    stop("Input (m) cannot be lower than 1")
  }
  if (m > mmax){
    stop("Input (m) is too high")
  }
  if (p > nrow(X) & m > mmax2){
    stop("Input (m) is too high: should be (much) smaller than sample size - 1")
  }
  if (!inherits(pinit, "numeric")){
    stop("Input (pinit) is of wrong class")
  }
  if (length(pinit) != 1){
    stop("Length input (pinit) must be one")
  }
  if (pinit <= 0){
    stop("Input (pinit) should be strictly positive")
  }
  if (pinit > 1){
    stop("Input (pinit) cannot exceed unity (1)")
  }
  if (!inherits(ccrit, "numeric")){
    stop("Input (ccrit) is of wrong class")
  }
  if (length(ccrit) != 1){
    stop("Length input (ccrit) must be one")
  }
  if (ccrit <= 0){
    stop("Input (ccrit) should be strictly positive")
  }
  if (ccrit >= .1){
    stop("Your convergence criterion (ccrit) is ideally (much) smaller than .1")
  }
  if (!inherits(rotation, "character")){
    stop("Input (rotation) is of wrong class")
  }
  if (length(rotation) != 1){
    stop("Length input (rotation) must be one")
  }
  if (!(rotation %in% c("none", "orthogonal", "oblique"))){
    stop("Rotation should be one of {'none', 'orthogonal', 'oblique'}")
  }
  if (rotation != "none" & m == 1){
    stop("Rotation not possible with single latent dimension. Set to 'none'.")
  }

  # Initialize
  OPTS <- list(retvec = TRUE, maxitr = 1000000)
  nsq  <- 1/sqrt((nrow(X) - 1))
  Svar <- apply(X, 2, var)
  Psi  <- pinit * Svar
  eps  <- .1
  iter <- 0

  # Iterative canonical estimation
  while (eps > ccrit){
    Psit   <- Psi
    psisq  <- sqrt(Psi)
    psisqi <- 1/psisq
    Xpsiq  <- X * rep(psisqi, each = nrow(X)) * nsq
    SD     <- svds(Xpsiq, k = m, nu = 0, nv = m, opts = OPTS)
    Lambda <- psisq * SD$v * rep(sqrt(SD$d^2 - 1), each = nrow(SD$v))
    Psi    <- Svar - rowSums(Lambda^2)
    eps    <- max(abs(Psit - Psi))
    iter   <- iter + 1
    print(paste("iteration", iter, sep = " "))
  }

  # Rotation
  if (rotation == "none"){
    Phi              <- diag(m)
    rotmatrix        <- diag(m)
    rownames(Lambda) <- colnames(X)
    HAMMER           <- list(Lambda = Lambda, Psi = Psi, Phi = Phi,
                             rotmatrix = rotmatrix, data = X)
  }
  if (rotation == "orthogonal"){
    V                <- varimax(Lambda, normalize = TRUE, eps = 1e-5)
    Phi              <- diag(m)
    rotmatrix        <- V$rotmat
    Lambda           <- as.matrix(unclass(V$loadings))
    rownames(Lambda) <- colnames(X)
    HAMMER           <- list(Lambda = Lambda, Psi = Psi, Phi = Phi,
                             rotmatrix = rotmatrix, data = X)
  }
  if (rotation == "oblique"){
    P                <- promax(Lambda, m = 4)
    Phi              <- solve(t(P$rotmat) %*% P$rotmat)
    rotmatrix        <- P$rotmat
    Lambda           <- as.matrix(unclass(P$loadings))
    rownames(Lambda) <- colnames(X)
    HAMMER           <- list(Lambda = Lambda, Psi = Psi, Phi = Phi,
                             rotmatrix = rotmatrix, data = X)
  }

  # Set S3 class and return
  class(HAMMER)  <- "HAMMER"
  return(HAMMER)
}



##------------------------------------------------------------------------------
##
## Factor analytic representation learning
##
##------------------------------------------------------------------------------

#' Factor analytic representation learning for high-dimensional data
#'
#' Function that finds, given a factor solution, the low-dimensional generative
#' source data. In the learning community this is understood as 'finding the
#' representation'. In the Psychometrics community this is understood as
#' 'factor scoring'.
#'
#' Once a factor model is fitted (the parameters are learned) one may desire
#' an estimate of the score each sample/object/individual would obtain on each
#' of the latent factors. Such scores are referred to as factor scores.
#' These scores represent the retrieval of the generative latent source data.
#' From another perspective, they provide a representation of the
#' high-dimensional data in low-dimensional latent space.
#' The function swiftly, given an output object stemming from the
#' \code{HAMMER.estimate} function, produces Thomson-type scores (Thomson, 1939).
#' These may be viewed as (empirical) Bayesian-type scores and can also be
#' justified as the best linear predictor of the latents given the observables.
#' Out of all linear predictors, this one has the lowest mean-squared error
#' between the predictor (proxy of the latent variable) and the latent variable.
#' Moreover, when the factor model holds, this linear predictors retrieves the
#' true latent factor \eqn{\xi}, irrespective of the distribution of \eqn{x}.
#' These and further details can be found in Peeters (2026).
#'
#' @param H An object of class \code{HAMMER} (stemming from the
#' \code{HAMMER.estimate} function).
#' @return The function returns a \code{data.frame} containing the factor
#' scores. Observations are represented in the rows. Each column represents a
#' latent factor.
#' @note The factor scores obtained through the best linear predictor are
#' scale-invariant. The determinacy of the retrieved latent factors
#' can be assessed with the \code{HAMMER.determinacy} function.
#' @author Carel F.W. Peeters <carel.peeters@@wur.nl>
#' @seealso \code{\link{HAMMER.dimension}}, \code{\link{HAMMER.estimate}},
#' \code{\link{HAMMER.determinacy}}
#' @references
#' Peeters, C.F.W. (2026).
#' Perspectives on Latent factor Indeterminacy and its Implications for
#' Data Representation. arXiv:2606.28854 \[stat.ML\].
#' \doi{10.48550/arXiv.2606.28854}
#'
#' Thomson, G. (1939). The Factorial Analysis of Human Ability.
#' London: University of Londen Press.
#'
#' @examples
#'
#' ## Obtain some high-dimensional data
#' ## In this case the packaged example data
#' data(ADMdata)
#' X = scale(ADmbolites)
#'
#' ## Select dimension
#' fdim <- HAMMER.dimension(X, maxdim = 20, method = "MP")
#'
#' ## Run estimation algorithm with selected dimension
#' FA <- HAMMER.estimate(X, m = fdim)
#'
#' ## Obtain the scores/latent representation
#' HAMMER.score(FA)
#'
#' @export
HAMMER.score <- function(H){
  ##############################################################################
  # Finds factor representation (scores) from data and given factor-solution
  # H > Object of class HAMMER. Usually stemming from HAMMER.estimate
  #
  # NOTES:
  # - The input data are assumed centered: hence center your data before using
  #   HAMMER.estimate
  # - The factor-scores are Thomson-type scores (have lowest MSE)
  # - The scores/representation are scale-invariant
  # - The more features you have used in HAMMER.estimate adhering to the factor
  #   model, the more the distribution of the scores reflects the true
  #   distribution of the latent variables it proxies for.
  # - The return-object is a data.frame
  ##############################################################################

  # Dependencies:
  # require("base")

  # Checks
  if (!inherits(H, "HAMMER")){
    stop("Input (H) should be of class 'HAMMER': see HAMMER.estimate")
  }

  # Define
  LM  <- H$Lambda
  UM  <- H$Psi
  PHi <- solve(H$Phi)
  X   <- H$data
  UMi <- 1/UM

  # Obtain factor scores
  scores <- as.data.frame(X %*% (UMi * LM) %*% solve(PHi + t(LM) %*% (UMi * LM)))

  # Return
  return(scores)
}



##------------------------------------------------------------------------------
##
## Factor analytic (in)determinacy metrics
##
##------------------------------------------------------------------------------

#' Factor analytic metrics for (in)determinacy evaluation
#'
#' Function that produces metrics on the (degree of) determinacy (uncertainty)
#' of the retrieved latent representation.
#'
#' When one has obtained a factor solution and obtained the factor scores (i.e.,
#' obtained the factor analytic data representation) it is of interest to
#' evaluate the uncertainty surrounding the latent representation. In the
#' Psychometric community this topic is known as (the evaluation of)
#' \emph{factor indeterminacy} and it is closely related to the topic of
#' \emph{latent variable collapse} in the variational autoencoder framework for
#' deep generative modeling (Peeters, 2026).
#'
#' The function produces several individual (i.e., per latent factor) and global
#' (i.e., over the collection of latent factors) metrics. The following
#' individual metrics are evaluated with the sample estimates stemming from
#' a call to \code{HAMMER.estimate}:
#' \itemize{
#'  \item The squared multiple correlation coefficient between the best linear
#'  predictor (proxy) of the latent factor (see \code{HAMMER.score}) and the
#'  true latent factor:
#'  \deqn{
#'    \Big[\mathbf{\Phi} - \big(\mathbf{\Phi}^{-1} - \mathbf{\Lambda}^{\top}
#'    \mathbf{\Psi}^{-1}\mathbf{\Lambda}\big)^{-1}\Big]_{kk} \equiv
#'    \rho(\hat{\xi}_k,\xi_k)^{2},
#'  }
#'  for \eqn{k = 1,\ldots, m} latent factors. One would like these correlations
#'  to be close to \eqn{1}. A coefficient indistinguishable from \eqn{1}
#'  implies full determinacy.
#'  \item The Guttman criterion (Guttman, 1955):
#'  \deqn{
#'    2\rho(\hat{\xi}_k,\xi_k)^{2} - 1,
#'  }
#'  for \eqn{k = 1,\ldots, m} latent factors. It represents the degree of
#'  conical contraction of possible directions of the true latent vector
#'  around the vector that represents the best linear predictor. The closer
#'  to \eqn{1}, the more determinate the retrieval of the latent data through
#'  the linear proxy.
#' }
#' The following global metrics are evaluated with the sample estimates stemming
#' from a call to \code{HAMMER.estimate}:
#' \itemize{
#'  \item The mean squared error between the best linear predictor (vector) and
#'  the true latent vector:
#'  \deqn{
#'    \|\xi - \hat{\xi}\|_{2}^{2} = \mathrm{tr}\big(\mathbf{\Phi}^{-1} -
#'    \mathbf{\Lambda}^{\top}
#'    \mathbf{\Psi}^{-1}\mathbf{\Lambda}\big)^{-1}.
#'  }
#'  The closer to zero the more the collection of retrieved individual factors
#'  is determinate.
#'  \item The matrix norm of the conditional covariance of \eqn{\xi|x}:
#'  \deqn{
#'    \Big\|\big(\mathbf{\Phi}^{-1} -
#'    \mathbf{\Lambda}^{\top}
#'    \mathbf{\Psi}^{-1}\mathbf{\Lambda}\big)^{-1}\Big\|,
#'  }
#'  where the norm can be any induced norm as they are equal when \eqn{p} is
#'  finite. The closer to zero the more the collection of retrieved individual
#'  factors is determinate.
#' }
#'
#' If the number of features \eqn{p} adhering to the model grows, determinacy
#' will increase. Full determinacy is then obtained in the feature-limit.
#' Full details of these topics and other metrics can be found in Peeters (2026).
#'
#' @param H An object of class \code{HAMMER} (stemming from the
#' \code{HAMMER.estimate} function).
#' @return The function returns a \code{list} object:
#' \item{Imetrics}{A \code{matrix} containing the individual determinacy
#' metrics.}
#' \item{Gmetrics}{A \code{matrix} containing the global determinacy
#' metrics.}
#' @author Carel F.W. Peeters <carel.peeters@@wur.nl>
#' @seealso \code{\link{HAMMER.dimension}}, \code{\link{HAMMER.estimate}},
#' \code{\link{HAMMER.score}}
#' @references Guttman, L. (1955). The determinacy of factor score matrices with
#' implications for five other basic problems of common factor theory.
#' British Journal of Mathematical and Statistical Psychology, 8: 65–81
#'
#' Peeters, C.F.W. (2026).
#' Perspectives on Latent factor Indeterminacy and its Implications for
#' Data Representation. arXiv:2606.28854 \[stat.ML\].
#' \doi{10.48550/arXiv.2606.28854}
#'
#' @examples
#'
#' ## Obtain some high-dimensional data
#' ## In this case the packaged example data
#' data(ADMdata)
#' X = scale(ADmbolites)
#'
#' ## Select dimension
#' fdim <- HAMMER.dimension(X, maxdim = 20, method = "MP")
#'
#' ## Run estimation algorithm with selected dimension
#' FA <- HAMMER.estimate(X, m = fdim)
#'
#' ## Obtain the scores/latent representation
#' scores <- HAMMER.score(FA)
#'
#' ## Asses determinacy latent representation
#' dmncy <- HAMMER.determinacy(FA)
#' dmncy$Imetrics
#' dmncy$Gmetrics
#'
#' @export
HAMMER.determinacy <- function(H){
  ##############################################################################
  # Function producing various (in)determinacy metrics for the latent factors
  # H > Object of class HAMMER. Usually stemming from HAMMER.estimate
  #
  # NOTES:
  # - Function produces individual (per latent factor) and global metrics
  ##############################################################################

  # Dependencies:
  # require("base")

  # Checks
  if (!inherits(H, "HAMMER")){
    stop("Input (H) should be of class 'HAMMER': see HAMMER.estimate")
  }

  # Define
  LM  <- H$Lambda
  UM  <- H$Psi
  PH  <- H$Phi
  PHi <- solve(PH)
  UMi <- 1/UM

  # Core quantity
  CC <- solve(PHi + t(LM) %*% (UMi * LM))

  # Individual metrics
  smc          <- diag(PH - CC)
  gb           <- diag(PH - 2 * CC)
  IM           <- rbind(smc, gb)
  colnames(IM) <- paste0("factor.", 1:ncol(CC))

  # Global metrics
  mse          <- .trace(CC)
  norm         <- max(abs(CC))
  GM           <- rbind(mse, norm)
  colnames(GM) <- "metrics"

  # Return
  return(list(Imetrics = IM, Gmetrics = GM))
}


