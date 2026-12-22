def g(mut l: List[Int]) -> Int:
    l.append(5)
    print("g")
    return len(l)


def f() -> Int:
    var l: List[Int] = [1]
    try:
        return g(l)
    finally:
        print("read", len(l))


def main():
    print("got", f())
    print("end")
