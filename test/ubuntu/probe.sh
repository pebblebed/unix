# Copyright 2026 Pebblebed Management Company, LLC.
# Continue after failures so one run captures all diagnostics.
probe() {
    echo "+ $*"
    local start=$SECONDS
    "$@"
    echo "status=$? elapsed=$((SECONDS-start))s"
}
dpkg-query -W libc6 bash apt dpkg gpgv
if [[ -f /old/hosts ]]; then
    cat /etc/hosts
fi
if [[ -f /old/apt.conf ]]; then
    export APT_CONFIG=/old/apt.conf
fi
if [[ ! -f /old/hosts ]]; then
    probe getent hosts archive.ubuntu.com
    probe getent hosts security.ubuntu.com
    probe getent ahosts archive.ubuntu.com
fi
probe apt-get update
probe apt-get -o APT::Sandbox::User=root update
# tzdata can prompt on the serial console during an unattended run.
export DEBIAN_FRONTEND=noninteractive
probe apt-get -o APT::Sandbox::User=root install -y \
    --no-install-recommends jq python3
probe python3 -c 'import ssl, urllib.request, pty, os; print("PY OK")'
probe jq -n '1+2'
probe jq --version
echo '{"a":1}' | probe jq .a
probe dpkg-query -W -f='${Package} ${Status}\n' \
    jq python3-minimal python3
