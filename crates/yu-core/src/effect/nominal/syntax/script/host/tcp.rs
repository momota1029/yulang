//! One native invocation owns these sockets. Handles in a suspended
//! computation are indices, never OS descriptors or clonable listeners.
use super::{BigInt, Response, RunError, Value, byte_values};
use std::{
    collections::{HashMap, VecDeque},
    io::{self, ErrorKind, Read, Write},
    net::{Ipv4Addr, Shutdown, TcpListener, TcpStream},
    time::Duration,
};

#[derive(Default)]
pub(super) struct Sockets {
    listeners: Vec<Listener>,
    replies: HashMap<u64, TcpStream>,
    last: u64,
}

struct Listener {
    socket: TcpListener,
    reading: VecDeque<(TcpStream, Vec<u8>)>,
}

fn failure(err: io::Error) -> Response {
    let tag = match err.kind() {
        ErrorKind::ConnectionRefused => 2,
        ErrorKind::AddrInUse => 3,
        ErrorKind::BrokenPipe | ErrorKind::NotConnected | ErrorKind::ConnectionReset => {
            return Response::NetError(4, None);
        }
        ErrorKind::TimedOut => return Response::NetError(5, None),
        _ => 6,
    };
    Response::NetError(tag, Some(err.to_string().into()))
}

impl Sockets {
    pub(super) fn bind(&mut self, port: &BigInt) -> Response {
        let Ok(port) = u16::try_from(port) else {
            return Response::NetError(6, Some("port outside 0..65535".into()));
        };
        let socket = match TcpListener::bind((Ipv4Addr::LOCALHOST, port)) {
            Ok(socket) => socket,
            Err(err) => return failure(err),
        };
        if let Err(err) = socket.set_nonblocking(true) {
            return failure(err);
        }
        self.listeners.push(Listener {
            socket,
            reading: VecDeque::new(),
        });
        Response::Listen(self.listeners.len().into())
    }

    fn listener(&mut self, id: &BigInt) -> Result<&mut Listener, RunError> {
        usize::try_from(id)
            .ok()
            .and_then(|n| n.checked_sub(1))
            .and_then(|i| self.listeners.get_mut(i))
            .ok_or_else(|| RunError::Abort("invalid listener".into()))
    }

    pub(super) fn port(&mut self, id: &BigInt) -> Result<Response, RunError> {
        let addr = self
            .listener(id)?
            .socket
            .local_addr()
            .map_err(RunError::Io)?;
        Ok(Response::Port(addr.port().into()))
    }

    pub(super) fn accept(
        &mut self,
        id: &BigInt,
        previous: Option<&BigInt>,
    ) -> Result<Response, RunError> {
        if let Some(previous) = previous {
            let previous = u64::try_from(previous).map_err(|_| RunError::InvalidImage)?;
            // The previous suffix may have finished without replying.
            self.replies.remove(&previous);
        }
        let (socket, bytes) = self.listener(id)?.receive().map_err(RunError::Io)?;
        self.last = self
            .last
            .checked_add(1)
            .ok_or_else(|| RunError::Abort("response slots exhausted".into()))?;
        self.replies.insert(self.last, socket);
        Ok(Response::Connection(
            self.last.into(),
            bytes,
            self.last.into(),
        ))
    }

    pub(super) fn respond(
        &mut self,
        slot: &BigInt,
        payload: &[Value],
    ) -> Result<Response, RunError> {
        let Some(mut socket) = u64::try_from(slot)
            .ok()
            .and_then(|id| self.replies.remove(&id))
        else {
            return Ok(Response::NetError(4, None));
        };
        let bytes = byte_values(payload)?;
        let result = socket
            .write_all(&bytes)
            .and_then(|_| socket.shutdown(Shutdown::Write));
        Ok(match result {
            Ok(()) => Response::Respond(None),
            Err(err) => failure(err),
        })
    }
}

impl Listener {
    // Give each connection a read per round. A sender that has not yet
    // signalled EOF must not hold up an already complete request.
    fn receive(&mut self) -> io::Result<(TcpStream, Vec<u8>)> {
        let mut buffer = [0u8; 8192];
        loop {
            let mut progress = false;
            match self.socket.accept() {
                Ok((socket, _)) => {
                    socket.set_nonblocking(true)?;
                    self.reading.push_back((socket, Vec::new()));
                    progress = true;
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        ErrorKind::WouldBlock
                            | ErrorKind::Interrupted
                            | ErrorKind::ConnectionAborted
                            | ErrorKind::ConnectionReset
                    ) =>
                {
                    ()
                }
                Err(e) => return Err(e),
            }
            for _ in 0..self.reading.len() {
                let (mut socket, mut bytes) = self.reading.pop_front().expect("one pending read");
                match socket.read(&mut buffer) {
                    Ok(0) => {
                        socket.set_nonblocking(false)?;
                        return Ok((socket, bytes));
                    }
                    Ok(n) => {
                        bytes.extend_from_slice(&buffer[..n]);
                        progress = true;
                    }
                    Err(e)
                        if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) =>
                    {
                        ()
                    }
                    // A broken connection did not yield a complete request.
                    Err(_) => continue,
                }
                self.reading.push_back((socket, bytes));
            }
            if !progress {
                std::thread::sleep(Duration::from_millis(2));
            }
        }
    }
}
