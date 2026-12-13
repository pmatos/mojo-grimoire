def pack(red: UInt16, green: UInt16, blue: UInt16) -> UInt16:
    return (red << 11) | (green << 5) | blue


def main():
    var pixel = pack(17, 35, 29)
    var red = (pixel >> 11) & 31
    var green = (pixel >> 5) & 63
    var blue = pixel & 31
    print(pixel)
    print(red, green, blue)
