def elapsed(first: UInt32, last: UInt32) -> UInt64:
    var ticks = last - first
    return UInt64(ticks) * 1000


def main():
    var first: UInt32 = 4294967292
    var last: UInt32 = 6
    var nanoseconds = elapsed(first, last)
    print(nanoseconds)
    print(Int(nanoseconds) // 1000)
