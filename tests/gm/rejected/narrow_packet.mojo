def payload_size(header: UInt16) -> UInt16:
    if header < 4:
        return 0
    return header - 4


def main():
    var length: UInt16 = 300
    var size: UInt8 = payload_size(length)
    print(size)
