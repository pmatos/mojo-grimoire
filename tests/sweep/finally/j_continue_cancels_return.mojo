def f() -> Int:
    for i in range(3):
        try:
            return i
        finally:
            print("fin", i)
            continue
    return 9


def main():
    print("got", f())
    print("end")
