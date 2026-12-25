package needs

import (
	"go/types"
	"strings"

	"miren.dev/proof/passes/contract"
)

const (
	clock  = contract.Clock
	fs     = contract.Fs
	net    = contract.Net
	env    = contract.Env
	random = contract.Random
	proc   = contract.Proc
)

// sealed lists the packages whose capabilities come from this table rather
// than their bodies, which end in system calls and runtime hooks the pass
// can't see through. A function of one gets its entry in entries, then the
// entry of the longest prefix of its name ending in "." there, then the
// package's default here. The table is part of the trusted base.
var sealed = map[string]contract.Caps{
	"time":                         0,
	"os":                           fs,
	"os/exec":                      proc | fs,
	"os/signal":                    proc,
	"net":                          net,
	"syscall":                      fs | net | env | proc,
	"internal/syscall/unix":        fs | net | env | proc,
	"internal/syscall/windows":     fs | net | env | proc,
	"internal/poll":                fs | net,
	"golang.org/x/sys/unix":        fs | net | env | proc,
	"golang.org/x/sys/windows":     fs | net | env | proc,
	"math/rand":                    random,
	"math/rand/v2":                 random,
	"crypto/rand":                  random,
	"crypto/internal/sysrand":      random,
	"crypto/internal/randutil":     random,
	"crypto/internal/fips140/drbg": random,
	"hash/maphash":                 random,
	// The runtime's hooks into the clock and system calls are reached
	// through the packages above.
	"runtime": 0,
}

// entries gives functions, methods by "(T)." prefixes, and package
// variables their capabilities, overriding their package's default.
var entries = map[string]contract.Caps{
	"time.Now":          clock,
	"time.Since":        clock,
	"time.Until":        clock,
	"time.Sleep":        clock,
	"time.After":        clock,
	"time.AfterFunc":    clock,
	"time.Tick":         clock,
	"time.NewTimer":     clock,
	"time.NewTicker":    clock,
	"time.LoadLocation": fs | env,

	"os.Stdin":               fs,
	"os.Stdout":              fs,
	"os.Stderr":              fs,
	"os.Args":                env,
	"os.Getenv":              env,
	"os.LookupEnv":           env,
	"os.Setenv":              env,
	"os.Unsetenv":            env,
	"os.Clearenv":            env,
	"os.Environ":             env,
	"os.ExpandEnv":           env,
	"os.TempDir":             env,
	"os.UserHomeDir":         env,
	"os.UserCacheDir":        env,
	"os.UserConfigDir":       env,
	"os.Hostname":            fs | env,
	"os.Exit":                proc,
	"os.Getpid":              proc,
	"os.Getppid":             proc,
	"os.Getuid":              proc,
	"os.Geteuid":             proc,
	"os.Getgid":              proc,
	"os.Getegid":             proc,
	"os.Getgroups":           proc,
	"os.StartProcess":        proc,
	"os.FindProcess":         proc,
	"os.Executable":          fs | proc,
	"(*os.Process).":         proc,
	"(*os.ProcessState).":    0,
	"os.IsExist":             0,
	"os.IsNotExist":          0,
	"os.IsPermission":        0,
	"os.IsTimeout":           0,
	"os.NewSyscallError":     0,
	"os.Expand":              0,
	"os.SameFile":            0,
	"os.Getpagesize":         0,
	"(*os.SyscallError).":    0,
	"(*os.fileStat).":        0,
	"os.ErrNotExist":         0,
	"os.ErrExist":            0,
	"os.ErrPermission":       0,
	"os.ErrClosed":           0,
	"os.ErrInvalid":          0,
	"os.ErrDeadlineExceeded": 0,
	"os.ErrProcessDone":      0,
	"os.ErrNoDeadline":       0,

	"(*os/exec.Error).":     0,
	"(*os/exec.ExitError).": 0,
	"os/exec.ErrNotFound":   0,
	"os/exec.ErrDot":        0,
	"os/exec.ErrWaitDelay":  0,

	"syscall.Getenv":         env,
	"syscall.Setenv":         env,
	"syscall.Unsetenv":       env,
	"syscall.Environ":        env,
	"syscall.Exit":           proc,
	"(syscall.Errno).":       0,
	"(syscall.Signal).":      0,
	"(*syscall.Timespec).":   0,
	"(*syscall.Timeval).":    0,
	"syscall.NsecToTimespec": 0,
	"syscall.NsecToTimeval":  0,

	// In-memory and parsing parts of net reach no network.
	"net.Pipe":                   0,
	"net.ParseIP":                0,
	"net.ParseCIDR":              0,
	"net.ParseMAC":               0,
	"net.IPv4":                   0,
	"net.IPv4Mask":               0,
	"net.CIDRMask":               0,
	"net.JoinHostPort":           0,
	"net.SplitHostPort":          0,
	"net.TCPAddrFromAddrPort":    0,
	"net.UDPAddrFromAddrPort":    0,
	"(net.IP).":                  0,
	"(*net.IP).":                 0,
	"(net.IPMask).":              0,
	"(*net.IPNet).":              0,
	"(net.HardwareAddr).":        0,
	"(*net.TCPAddr).":            0,
	"(*net.UDPAddr).":            0,
	"(*net.UnixAddr).":           0,
	"(*net.IPAddr).":             0,
	"(*net.OpError).":            0,
	"(*net.AddrError).":          0,
	"(*net.DNSError).":           0,
	"(*net.ParseError).":         0,
	"(net.UnknownNetworkError).": 0,
	"(net.InvalidAddrError).":    0,
	"(*net.pipe).":               0,
	"(*net.pipeAddr).":           0,
	"(net.pipeAddr).":            0,
	"net.ErrClosed":              0,
	"net.ErrWriteToConnected":    0,
	"net.IPv4bcast":              0,
	"net.IPv4allsys":             0,
	"net.IPv4allrouter":          0,
	"net.IPv4zero":               0,
	"net.IPv6zero":               0,
	"net.IPv6unspecified":        0,
	"net.IPv6loopback":           0,

	// Generators made from an explicit seed are deterministic.
	"math/rand.New":            0,
	"math/rand.NewSource":      0,
	"math/rand.NewZipf":        0,
	"(*math/rand.Rand).":       0,
	"(*math/rand.Zipf).":       0,
	"(*math/rand.rngSource).":  0,
	"math/rand/v2.New":         0,
	"math/rand/v2.NewPCG":      0,
	"math/rand/v2.NewChaCha8":  0,
	"math/rand/v2.NewZipf":     0,
	"(*math/rand/v2.Rand).":    0,
	"(*math/rand/v2.PCG).":     0,
	"(*math/rand/v2.ChaCha8).": 0,
	"(*math/rand/v2.Zipf).":    0,

	// Hashing with a seed the caller made is deterministic.
	"hash/maphash.Bytes":           0,
	"hash/maphash.String":          0,
	"hash/maphash.Comparable":      0,
	"hash/maphash.WriteComparable": 0,
	"(hash/maphash.Seed).":         0,
}

// tableCaps returns the capabilities of a function or package variable of
// a sealed package, and whether its package is sealed.
func tableCaps(obj types.Object) (contract.Caps, bool) {
	if obj.Pkg() == nil {
		return 0, false
	}
	def, ok := sealed[obj.Pkg().Path()]
	if !ok {
		return 0, false
	}
	name := obj.Pkg().Path() + "." + obj.Name()
	if fn, ok := obj.(*types.Func); ok {
		name = fn.Origin().FullName()
	}
	if c, ok := entries[name]; ok {
		return c, true
	}
	if i := strings.Index(name, ")."); i > 0 {
		if c, ok := entries[name[:i+2]]; ok {
			return c, true
		}
	}
	return def, true
}
