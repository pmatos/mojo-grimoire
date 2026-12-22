def f(ref a: Int, k: Int) -> ref [a] Int:
    for i in range(3):
        try:
            if i == k:
                return a
        finally:
            print("read", i)
    return a


def main():
    var a = 1
    f(a, 1) = 5
    print("got", a)
    print("got", f(a, 7))
