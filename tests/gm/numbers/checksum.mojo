def checksum(input: List[Int]) -> UInt8:
    var result: UInt8 = 0
    for i in range(len(input)):
        result = result + UInt8(input[i])
    return result


def main():
    var packet: List[Int] = [250, 9, 0, 7]
    print(checksum(packet))
    packet.append(246)
    print(checksum(packet))
