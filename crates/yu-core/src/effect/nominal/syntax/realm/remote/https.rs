//! Resolve once for each actual connection. Git smart HTTP and the static
//! index share this policy, including when resolving transitive imports.
use super::super::Error;
use std::{
    io::{self, Read},
    net::IpAddr,
    path::Path,
    time::Duration,
};
use ureq::{
    Agent,
    config::Config,
    http::Uri,
    unversioned::{
        resolver::{DefaultResolver, ResolvedSocketAddrs, Resolver},
        transport::{DefaultConnector, NextTimeout},
    },
};

pub(super) struct Client<'a> {
    library: &'a str,
    agent: Agent,
}

impl<'a> Client<'a> {
    pub fn new(library: &'a str, agent: Agent) -> Result<Self, Error> {
        if yu_syntax::remote_library(library).as_deref() != Some(library) {
            return Err(Error::Outside(library.into()));
        }
        Ok(Self { library, agent })
    }

    pub fn transport(allowed: String, tls: ureq::tls::TlsConfig) -> Agent {
        let config = Agent::config_builder()
            .tls_config(tls)
            .https_only(true)
            .max_redirects(0)
            .http_status_as_error(false)
            .proxy(None)
            .timeout_global(Some(Duration::from_secs(30)))
            .max_response_header_size(64 * 1024)
            .build();
        Agent::with_parts(config, DefaultConnector::default(), Addresses(allowed))
    }

    // Only the version index caller may interpret a missing resource as a
    // different protocol. The caller supplies a fixed or version-derived path.
    pub fn request(
        &self,
        path: &str,
        post: Option<&[u8]>,
        limit: usize,
    ) -> Result<Option<Vec<u8>>, Error> {
        let url = format!("https://{}{path}", self.library);
        let response = match post {
            Some(body) => self
                .agent
                .post(&url)
                .header("Content-Type", "application/x-git-upload-pack-request")
                .header("Accept", "application/x-git-upload-pack-result")
                .send(body),
            None => self.agent.get(&url).call(),
        };
        let source = Path::new(&url);
        let mut response = response.map_err(|e| Error::invalid(source, e.to_string()))?;
        match response.status().as_u16() {
            200 => (),
            404 => return Ok(None),
            code => {
                return Err(Error::invalid(
                    source,
                    format!("unexpected HTTP status {code}"),
                ));
            }
        }
        let mut bytes = Vec::new();
        response
            .body_mut()
            .as_reader()
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| Error::invalid(source, e.to_string()))?;
        if bytes.len() > limit {
            return Err(Error::invalid(source, "response exceeds size limit"));
        }
        Ok(Some(bytes))
    }
    pub fn required(
        &self,
        path: &str,
        post: Option<&[u8]>,
        limit: usize,
    ) -> Result<Vec<u8>, Error> {
        self.request(path, post, limit)?
            .ok_or_else(|| Error::invalid(Path::new(self.library), format!("HTTP 404 for {path}")))
    }
}

#[derive(Debug)]
struct Addresses(String);

impl Addresses {
    fn allows(&self, uri: &Uri) -> bool {
        let host = uri.host().unwrap_or_default();
        let port = uri.port_u16().unwrap_or(443);
        let pair = format!("{host}:{port}");
        self.0.split(',').any(|allowed| {
            let allowed = allowed.trim();
            pair.eq_ignore_ascii_case(allowed)
                || (port == 443 && host.eq_ignore_ascii_case(allowed))
        })
    }
}

impl Resolver for Addresses {
    fn resolve(
        &self,
        uri: &Uri,
        config: &Config,
        timeout: NextTimeout,
    ) -> Result<ResolvedSocketAddrs, ureq::Error> {
        let addresses = DefaultResolver::default().resolve(uri, config, timeout)?;
        if !self.allows(uri) && addresses.iter().any(|addr| !public(addr.ip())) {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "non-public address blocked; authorize this host and port with YUAMI_PRIVATE_HOSTS",
            )
            .into());
        }
        Ok(addresses)
    }
}

// Conservative global-unicast subset. Exclude special-use, documentation,
// translation and tunneling ranges as well as loopback and private networks.
fn public(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v4) => {
            let [a, b, c, _] = v4.octets();
            a != 0
                && a < 224
                && !v4.is_private()
                && !v4.is_loopback()
                && !v4.is_link_local()
                && !v4.is_documentation()
                && !matches!(
                    (a, b, c),
                    (100, 64..=127, _) | (192, 0, 0) | (192, 88, 99) | (198, 18..=19, _)
                )
        }
        IpAddr::V6(v6) => {
            let [a, b, ..] = v6.segments();
            (0x2000..=0x3fff).contains(&a)
                && !matches!(
                    (a, b),
                    (0x2001, 0..=0x1ff | 0xdb8) | (0x2002, _) | (0x3fff, 0..=0xfff)
                )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_networks_are_opted_in_per_authority() {
        let allowed = Addresses("code.example.org:8443, PRIVATE.test".into());
        for url in [
            "https://code.example.org:8443/a",
            "https://private.test/b",
            "https://private.test:443/c",
        ] {
            assert!(allowed.allows(&url.parse().unwrap()), "{url}");
        }
        for url in [
            "https://code.example.org/a",
            "https://other.code.example.org:8443/a",
            "https://private.test:444/c",
        ] {
            assert!(!allowed.allows(&url.parse().unwrap()), "{url}");
        }
        for ip in [
            "0.0.0.0",
            "127.0.0.2",
            "10.10.10.10",
            "100.100.1.1",
            "192.168.1.1",
            "172.31.0.1",
            "192.0.2.1",
            "198.19.1.1",
            "224.0.0.1",
            "169.254.10.1",
            "::1",
            "::ffff:127.0.0.1",
            "2001:db8::a",
            "64:ff9b::a00:1",
            "2002:a00::1",
            "fe80::2",
            "fc00::2",
            "ff02::2",
        ] {
            assert!(!public(ip.parse().unwrap()), "{ip}");
        }
        for ip in ["1.1.1.1", "2606:4700:4700::1111"] {
            assert!(public(ip.parse().unwrap()), "{ip}");
        }
    }
}
