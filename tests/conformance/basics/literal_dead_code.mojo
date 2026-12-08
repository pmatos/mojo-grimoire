def g(b: Bool) -> Bool:
    print("g", b)
    return b


def main():
    var r = ((4611686018427387904 * 4) == 0) or g(True)
    print(r)
