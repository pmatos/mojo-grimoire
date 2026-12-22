def ap(f: def() thin):
    f()


def main():
    def g():
        print("g")
    ap(g)
    print("end")
