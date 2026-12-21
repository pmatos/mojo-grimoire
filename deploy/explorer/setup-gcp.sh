#!/usr/bin/env bash
# One-time setup, by the human, of the Google Cloud project that runs the
# published explorer's run service
# (docs/decisions/conformance-explorer.md#the-run-service).
# Run it in Google Cloud Shell, signed in as the project's owner:
#   bash setup-gcp.sh PROJECT_ID BILLING_ACCOUNT_ID [REGION] [CURRENCY]
# PROJECT_ID is new, such as mojo-grimoire-explorer; BILLING_ACCOUNT_ID is
# from `gcloud billing accounts list`; REGION defaults to europe-west1 and
# CURRENCY, the billing account's, to EUR.
#
# It makes the project, links billing (Cloud Run's free tier needs it), and
# makes:
# - an Artifact Registry repository `explorer` for the service's image;
# - a service account `explorer-run` with no roles, that the service runs as;
# - a service account `explorer-deploy`, that GitHub Actions deploys as,
#   through workload identity federation: only a workflow of
#   pmatos/mojo-grimoire running on main can use it, and no key exists;
# - a budget of 1 in CURRENCY that mails the billing account's admins at
#   50% and 100%.
# The default VPC network, which comes with the Compute API, is how the
# service is kept off the internet: its traffic goes to that network, which
# has no route out (no Cloud NAT).
# At the end it prints the repository variables for GitHub.
set -euo pipefail

if [[ $# -lt 2 || $# -gt 4 ]]; then
    echo "Usage: $0 PROJECT_ID BILLING_ACCOUNT_ID [REGION] [CURRENCY]" >&2
    exit 2
fi
project=$1
billing=$2
region=${3:-europe-west1}
currency=${4:-EUR}
repo=pmatos/mojo-grimoire

if ! gcloud projects describe "$project" >/dev/null 2>&1; then
    gcloud projects create "$project" --name="mojo-grimoire explorer"
fi
gcloud billing projects link "$project" --billing-account="$billing"
gcloud config set project "$project"
gcloud services enable run.googleapis.com artifactregistry.googleapis.com \
    iamcredentials.googleapis.com sts.googleapis.com compute.googleapis.com \
    billingbudgets.googleapis.com

number=$(gcloud projects describe "$project" --format='value(projectNumber)')

if ! gcloud artifacts repositories describe explorer --location="$region" >/dev/null 2>&1; then
    gcloud artifacts repositories create explorer --repository-format=docker \
        --location="$region" --description="The explorer's run service"
fi
# Keep only the newest images.
gcloud artifacts repositories set-cleanup-policies explorer --location="$region" \
    --policy=/dev/stdin <<'JSON'
[{"name": "keep-recent", "action": {"type": "Keep"}, "mostRecentVersions": {"keepCount": 3}},
 {"name": "delete-old", "action": {"type": "Delete"}, "condition": {"tagState": "any"}}]
JSON

for sa in explorer-run explorer-deploy; do
    if ! gcloud iam service-accounts describe "$sa@$project.iam.gserviceaccount.com" >/dev/null 2>&1; then
        gcloud iam service-accounts create "$sa"
    fi
done
run_sa=explorer-run@$project.iam.gserviceaccount.com
deploy_sa=explorer-deploy@$project.iam.gserviceaccount.com

for role in roles/run.admin roles/artifactregistry.writer roles/compute.networkViewer; do
    gcloud projects add-iam-policy-binding "$project" --condition=None \
        --member="serviceAccount:$deploy_sa" --role="$role" >/dev/null
done
# The deployer may make the service run as explorer-run, and as no other.
gcloud iam service-accounts add-iam-policy-binding "$run_sa" \
    --member="serviceAccount:$deploy_sa" --role=roles/iam.serviceAccountUser >/dev/null

if ! gcloud iam workload-identity-pools describe github --location=global >/dev/null 2>&1; then
    gcloud iam workload-identity-pools create github --location=global \
        --display-name="GitHub Actions"
fi
if ! gcloud iam workload-identity-pools providers describe github --location=global \
    --workload-identity-pool=github >/dev/null 2>&1; then
    gcloud iam workload-identity-pools providers create-oidc github --location=global \
        --workload-identity-pool=github --display-name="GitHub Actions" \
        --issuer-uri=https://token.actions.githubusercontent.com \
        --attribute-mapping=google.subject=assertion.sub,attribute.repository=assertion.repository,attribute.ref=assertion.ref \
        --attribute-condition="assertion.repository == '$repo' && assertion.ref == 'refs/heads/main'"
fi
gcloud iam service-accounts add-iam-policy-binding "$deploy_sa" \
    --role=roles/iam.workloadIdentityUser \
    --member="principalSet://iam.googleapis.com/projects/$number/locations/global/workloadIdentityPools/github/attribute.repository/$repo" >/dev/null

if ! gcloud billing budgets list --billing-account="$billing" \
    --format='value(displayName)' | grep -qx "mojo-grimoire explorer"; then
    gcloud billing budgets create --billing-account="$billing" \
        --display-name="mojo-grimoire explorer" --budget-amount="1$currency" \
        --filter-projects="projects/$project" \
        --threshold-rule=percent=0.5 --threshold-rule=percent=1.0
fi

cat <<EOF

Done. Add these variables to the repository, under Settings, Secrets and
variables, Actions, Variables (none of them is a secret):

  GCP_PROJECT       $project
  GCP_REGION        $region
  GCP_WIF_PROVIDER  projects/$number/locations/global/workloadIdentityPools/github/providers/github
  GCP_DEPLOY_SA     $deploy_sa
  GCP_RUN_SA        $run_sa

Then run the workflow "Explorer service" once. Its summary gives the
service's address: add it as EXPLORER_SERVICE_URL, and the next deploy of
the site sends the explorer's runs there.
EOF
