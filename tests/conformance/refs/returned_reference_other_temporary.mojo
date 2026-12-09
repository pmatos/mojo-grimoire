def choose(ref a: Int, ref b: Int) -> ref [a] Int:
    return a


def get(ref y: Int) -> ref [y] Int:
    return choose(y, 1)


def main():
    var x = 7
    print(get(x))
