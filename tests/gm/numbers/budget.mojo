def remaining(limit: Int64, count: UInt, unit: Int64) -> Int64:
    return limit - Int64(count) * unit


def main():
    var allowance: Int64 = 12000000000
    var fee: Int64 = 4500000000
    var count: UInt = 2
    print(remaining(allowance, count, fee))
    count += 1
    print(remaining(allowance, count, fee))
