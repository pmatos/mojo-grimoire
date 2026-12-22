def ap[f: def(Int) thin -> Int]() -> Int:
    return f(1)


def main():
    def g(i: Int) -> Int:
        return i + 1
    print(ap[g]())
