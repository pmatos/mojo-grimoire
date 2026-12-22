def g(x: List[Int]):
    print(x)


def main():
    var c = True
    g([1] if c else [2])
