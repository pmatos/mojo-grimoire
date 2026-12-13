def identity(ref x: Int) -> ref[x] Int:
    return x


def main():
    var a = 1
    var b = 2
    ref x = identity(identity(a))
    x = 3
    print(identity(a), b)
