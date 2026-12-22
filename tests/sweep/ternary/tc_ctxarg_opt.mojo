def g(x: Optional[Int]):
    print(x)


def main():
    var c = True
    g(1 if c else None)
