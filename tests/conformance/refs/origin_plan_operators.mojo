def identity(ref x: Int) -> ref[x] Int:
    return x


def main():
    var a = 1
    var b = 3
    b = -identity(identity(a)) + b
    print(b)
