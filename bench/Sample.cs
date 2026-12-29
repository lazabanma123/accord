using System;
using System.Diagnostics;
using System.IO;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading.Tasks;

// 延续 v1 accord-bench 的独立进程口径。保留同一个句柄直到退出，
// 读 Windows 记录的进程峰值，避免把最后一次轮询的驻留量当成峰值。
public sealed class AccordSample {
    [StructLayout(LayoutKind.Sequential)]
    private struct Counters {
        public uint Size, Faults;
        public UIntPtr Peak, Working, P1, P2, P3, P4, P5, P6;
    }

    [DllImport("psapi.dll")]
    private static extern bool GetProcessMemoryInfo(IntPtr handle, out Counters counters, int bytes);

    public int Exit;
    public double Milliseconds;
    public ulong PeakBytes;
    public byte[] Output;
    public string Error;

    public static AccordSample Run(string directory, string exe, string[] args, int threads) {
        var start = new ProcessStartInfo(exe) {
            WorkingDirectory = directory, UseShellExecute = false,
            RedirectStandardOutput = true, RedirectStandardError = true,
            StandardErrorEncoding = Encoding.UTF8, CreateNoWindow = true
        };
        foreach (var a in args) start.ArgumentList.Add(a);
        start.Environment.Remove("G4_SQL_FAIL");
        start.Environment.Remove("G4_STOP_BEFORE_REPLACE");
        if (threads > 0) start.Environment["ACCORD_PAR_THREADS"] = threads.ToString();

        using var output = new MemoryStream();
        using var proc = new Process { StartInfo = start };
        var clock = Stopwatch.StartNew();
        proc.Start();
        var handle = proc.Handle;
        var stdout = proc.StandardOutput.BaseStream.CopyToAsync(output);
        var stderr = proc.StandardError.ReadToEndAsync();
        if (!proc.WaitForExit(120000)) {
            proc.Kill(true);
            proc.WaitForExit();
            throw new TimeoutException(exe);
        }
        clock.Stop();
        Task.WaitAll(stdout, stderr);
        if (!GetProcessMemoryInfo(handle, out var m, Marshal.SizeOf<Counters>()) || m.Peak == UIntPtr.Zero)
            throw new InvalidOperationException("No peak working set for " + exe);
        return new AccordSample {
            Exit = proc.ExitCode, Milliseconds = clock.Elapsed.TotalMilliseconds,
            PeakBytes = m.Peak.ToUInt64(), Output = output.ToArray(), Error = stderr.Result
        };
    }
}
