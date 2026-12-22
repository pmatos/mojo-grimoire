struct S:
    var a: Int
    var b: Int

    def __init__(out self, k: Int):
        self.a = k
        try:
            if k == 1:
                return
        finally:
            print("fin")
        self.b = 9


def main():
    var s = S(1)
    print(s.a, s.b)
