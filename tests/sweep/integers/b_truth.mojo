def main():
    print(Bool(Int8(0)), Bool(Int8(-1)), Bool(UInt64(0)), Bool(UInt8(3)))
    if Int8(0):
        print("yes")
    else:
        print("no")
    if UInt16(256):
        print("yes")
    var n = Int32(3)
    while n:
        n -= 1
    print(n, not Int8(0), not UInt8(5))
