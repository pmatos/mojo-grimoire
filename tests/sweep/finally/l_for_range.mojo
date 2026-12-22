def f(n: Int) -> Int:
    for i in range(1, n):
        try:
            return i
        finally:
            print("read", i)
    return -1


def main():
    print("got", f(2))
    print("got", f(0))
    print("end")
