def adjust(raw: Int16, delta: Int8) -> Int32:
    var corrected = raw + Int16(delta)
    return Int32(corrected) * 100


def main():
    var reading: Int16 = 270
    var bias: Int8 = -12
    var previous: Int32 = 24000
    var now = adjust(reading, bias)
    print(now, now > previous)
