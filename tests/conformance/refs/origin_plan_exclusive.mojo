def identity(ref x: Int) -> ref[x] Int:
    return x


def pick(ref x: Int, ref y: Int, b: Bool) -> ref[x, y] Int:
    if b:
        return x
    return y


def main():
    var a = 1
    var b = 2
    print(pick(identity(a), identity(identity(a)), b > 1))
