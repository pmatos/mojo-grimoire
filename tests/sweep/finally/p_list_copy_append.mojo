def f() -> List[Int]:
    var l: List[Int] = [1]
    try:
        return l.copy()
    finally:
        l.append(2)
        print("read", len(l))


def main():
    print("got", len(f()))
    print("end")
