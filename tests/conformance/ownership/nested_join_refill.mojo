@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print(self.id)

@fieldwise_init
struct W(Movable):
    var a: C
    var b: C

def take(var c: C) -> C:
    return c^

def main():
 var a = 0
 var w = W(C(1), C(2))
 while a < 0:
  while a < 0:
   while a < 0:
    print(w.a.id)
    w.a = C(a)
   w.a = C(a)
  w.a = C(a)
 print("end")
