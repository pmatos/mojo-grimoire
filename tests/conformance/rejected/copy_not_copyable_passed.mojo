@fieldwise_init
struct R(Movable):
    var id: Int

def take(r: R) -> Int:
    return r.id

def main():
    var a = R(2)
    print(take(a.copy()))
