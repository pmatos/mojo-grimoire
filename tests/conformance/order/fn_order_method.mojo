struct S(Movable):
    def m(self, x: Missing, f: def(a: Int, Int) thin):
        pass

def main():
    print(1)
