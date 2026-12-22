def gen1[K: Writable](k: K) -> Int:
    def f() {imm k} -> Int:
        print("k", k)
        return 7
    return f()


def main():
    var x = 1
    print(gen1(4))
