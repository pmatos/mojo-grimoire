def f(n: Int) -> Int:
    var i = n
    try:
        try:
            return i
        finally:
            print("inner", i)
    finally:
        print("read", i)


def main():
    print("got", f(2))
    print("end")
