@fieldwise_init
struct S(Copyable):
    var x: Int
    ; var y: Int
  ; var z: Int
    ; pass

    def f(self):
        print(self.x)
        ; print(self.y)


def main():
    var s = S(1, 2, 3)
    s.f()
    print(s.z)
