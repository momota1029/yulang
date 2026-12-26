//! One synchronous request. No client state or response is stored in the
//! checked program. A non-2xx status is still a completed exchange.
use super::Value;
use std::{
    io::{self, Read},
    time::{Duration, Instant},
};
use ureq::{
    Agent,
    config::AutoHeaderValue,
    http::{HeaderMap, HeaderName, HeaderValue, Method, Request, Uri, header},
};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
pub(super) struct Limits {
    pub timeout: Duration,
    pub body: usize,
    pub headers: usize,
}

#[derive(Debug)]
pub(super) struct Reply {
    pub status: u16,
    pub headers: Vec<(String, Vec<u8>)>,
    pub body: Vec<u8>,
}

impl Limits {
    pub(super) fn read([timeout, body, headers]: [&Value; 3]) -> io::Result<Self> {
        let Value::Num(timeout) = timeout else {
            return Err(invalid("invalid HTTP timeout"));
        };
        let ms = u64::try_from(timeout).map_err(|_| invalid("invalid HTTP timeout"))?;
        Ok(Self {
            timeout: Duration::from_millis(ms),
            body: size(body)?,
            headers: size(headers)?,
        })
    }
}

fn size(value: &Value) -> io::Result<usize> {
    let Value::Num(n) = value else {
        return Err(invalid("invalid HTTP size"));
    };
    usize::try_from(n).map_err(|_| invalid("invalid HTTP size"))
}

pub(super) fn octets(xs: &[Value], limit: usize) -> io::Result<Vec<u8>> {
    if xs.len() > limit {
        return Err(invalid("HTTP request exceeds the limit"));
    }
    xs.iter()
        .map(|x| {
            let Value::Num(n) = x else {
                return Err(invalid("invalid HTTP byte"));
            };
            u8::try_from(n).map_err(|_| invalid("invalid HTTP byte"))
        })
        .collect()
}

pub(super) fn headers<'a>(
    names: &'a [Value],
    lengths: &[Value],
    mut data: &'a [u8],
    limit: usize,
) -> io::Result<Vec<(&'a str, &'a [u8])>> {
    let malformed = || invalid("invalid HTTP header columns");
    if names.len() != lengths.len() {
        return Err(malformed());
    }
    // Bound the temporary vector before decoding each name and value.
    if names.len() > limit / b"x: \r\n".len() {
        return Err(invalid("HTTP request headers exceed the limit"));
    }
    let mut fields = Vec::with_capacity(names.len());
    for (name, length) in names.iter().zip(lengths) {
        let Value::Text(name) = name else {
            return Err(malformed());
        };
        let (value, rest) = data.split_at_checked(size(length)?).ok_or_else(malformed)?;
        fields.push((name.as_ref(), value));
        data = rest;
    }
    if !data.is_empty() {
        return Err(malformed());
    }
    Ok(fields)
}

pub(super) fn send<'a>(
    url: &str,
    headers: impl IntoIterator<Item = (&'a str, &'a [u8])>,
    post: Option<&[u8]>,
    limits: Limits,
) -> io::Result<Reply> {
    exchange(url, headers, post, limits, ureq::tls::TlsConfig::default())
}

fn exchange<'a>(
    url: &str,
    headers: impl IntoIterator<Item = (&'a str, &'a [u8])>,
    post: Option<&[u8]>,
    limits: Limits,
    tls: ureq::tls::TlsConfig,
) -> io::Result<Reply> {
    let deadline = Instant::now()
        .checked_add(limits.timeout)
        .ok_or_else(|| invalid("HTTP timeout is too large"))?;
    if post.is_some_and(|b| b.len() > limits.body) {
        return Err(invalid("HTTP request body exceeds the limit"));
    }
    let uri: Uri = url.parse().map_err(io::Error::other)?;
    if !matches!(uri.scheme_str(), Some("http" | "https")) {
        return Err(invalid("expected an HTTP or HTTPS URL"));
    }
    let authority = uri
        .authority()
        .ok_or_else(|| invalid("missing HTTP host"))?;
    if authority.as_str().contains('@') {
        return Err(invalid("supply authorization as an HTTP header"));
    }
    let method = if post.is_some() {
        Method::POST
    } else {
        Method::GET
    };
    let fields = request_headers(
        &method,
        &uri,
        authority.as_str(),
        headers,
        post.map(<[u8]>::len),
        limits.headers,
    )?;
    let timeout = remaining(deadline)?;
    let config = Agent::config_builder()
        .tls_config(tls)
        .http_status_as_error(false)
        .max_redirects(0)
        .proxy(None)
        .user_agent(AutoHeaderValue::None)
        .accept(AutoHeaderValue::None)
        .accept_encoding(AutoHeaderValue::None)
        .timeout_global(Some(timeout))
        .max_response_header_size(limits.headers)
        .build();
    let agent = Agent::new_with_config(config);
    let mut request = Request::builder().method(method).uri(uri);
    *request
        .headers_mut()
        .ok_or_else(|| invalid("invalid HTTP request"))? = fields;
    let mut response = match post {
        Some(data) => agent.run(request.body(data).map_err(io::Error::other)?),
        None => agent.run(request.body(()).map_err(io::Error::other)?),
    }
    .map_err(io::Error::other)?;
    let status = response.status().as_u16();
    let headers = response
        .headers()
        .iter()
        .map(|(key, value)| (key.as_str().to_owned(), value.as_bytes().to_vec()))
        .collect();
    // Read only one byte beyond the limit, including for a response
    // with no announced length. Never reserve based on Content-Length.
    let mut body = Vec::new();
    let mut reader = response
        .body_mut()
        .as_reader()
        .take((limits.body as u64).saturating_add(1));
    reader.read_to_end(&mut body)?;
    if body.len() > limits.body {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "HTTP response body exceeds the limit",
        ));
    }
    remaining(deadline)?;
    Ok(Reply {
        status,
        headers,
        body,
    })
}

fn remaining(deadline: Instant) -> io::Result<Duration> {
    deadline
        .checked_duration_since(Instant::now())
        .filter(|t| !t.is_zero())
        .ok_or_else(|| io::Error::new(io::ErrorKind::TimedOut, "HTTP timeout"))
}

fn invalid(reason: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, reason)
}

fn request_headers<'a>(
    method: &Method,
    uri: &Uri,
    authority: &str,
    headers: impl IntoIterator<Item = (&'a str, &'a [u8])>,
    post: Option<usize>,
    mut budget: usize,
) -> io::Result<HeaderMap> {
    // Count the start line and final CRLF, just as the response
    // reader does. Include every field the transport would add.
    let target = uri.path_and_query().map_or("/", |x| x.as_str());
    let overflow = || invalid("HTTP request headers exceed the limit");
    let mut charge = |n| {
        budget = budget.checked_sub(n).ok_or_else(overflow)?;
        Ok::<_, io::Error>(())
    };
    charge(method.as_str().len())?;
    charge(target.len())?;
    charge(b"  HTTP/1.1\r\n\r\n".len())?;
    let mut fields = HeaderMap::new();
    let mut append = |name: &str, value: &[u8]| {
        charge(name.len())?;
        charge(value.len())?;
        charge(b": \r\n".len())?;
        let key = HeaderName::from_bytes(name.as_bytes()).map_err(io::Error::other)?;
        let value = HeaderValue::from_bytes(value).map_err(io::Error::other)?;
        fields.try_append(key, value).map_err(io::Error::other)?;
        Ok::<_, io::Error>(())
    };
    let mut host = false;
    let mut length = false;
    for (name, value) in headers {
        if name.eq_ignore_ascii_case("host") && std::mem::replace(&mut host, true) {
            return Err(invalid("duplicate HTTP Host header"));
        }
        if name.eq_ignore_ascii_case("content-length") {
            if length || value != post.unwrap_or(0).to_string().as_bytes() {
                return Err(invalid("inconsistent HTTP Content-Length"));
            }
            length = true;
        }
        if name.eq_ignore_ascii_case("transfer-encoding") {
            return Err(invalid("HTTP request body has a fixed length"));
        }
        append(name, value)?;
    }
    if !host {
        append(header::HOST.as_str(), authority.as_bytes())?;
    }
    if !length && let Some(n) = post {
        append(header::CONTENT_LENGTH.as_str(), n.to_string().as_bytes())?;
    }
    Ok(fields)
}
