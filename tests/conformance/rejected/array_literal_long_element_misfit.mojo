@fieldwise_init
struct W(Movable, ImplicitlyCopyable):
    var k: Int

def main():
    var z: Int = 3
    var b: Bool = True
    var ys: List[Int] = [1]
    var w = W(1)
    var a: Array[Int, 2] = [z, z, b]
    print(1)
