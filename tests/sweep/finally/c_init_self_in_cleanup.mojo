struct S:
    var a: Int
    var b: Int

    def __init__(out self, k: Int):
        self.a = k
        try:
            if k == 1:
                return
        finally:
            self.b = 5
        self.a = 9


def main():
    var s = S(1)
    print(s.a, s.b)
    var t = S(2)
    print(t.a, t.b)
