def pick(c: Bool, ref a: Int, ref b: Int) -> ref[a, b] Int:
    if c:
        return a
    return b


def main():
    var x = 1
    var y = 2
    ref r = pick(True, x, y)
    print(r, x)
