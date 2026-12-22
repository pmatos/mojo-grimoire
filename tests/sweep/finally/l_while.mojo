def f() -> Int:
    var i = 0
    while i < 5:
        i += 1
        try:
            if i == 3:
                return i
        finally:
            print("read", i)
    return -1


def main():
    print("got", f())
    print("end")
