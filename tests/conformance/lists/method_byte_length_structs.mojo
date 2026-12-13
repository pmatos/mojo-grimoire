@fieldwise_init
struct IntBool(Movable):
    var a: Int
    var b: Bool


@fieldwise_init
struct BoolIntBool(Movable):
    var a: Bool
    var b: Int
    var c: Bool


@fieldwise_init
struct Empty(Movable):
    pass


@fieldwise_init
struct Outer(Movable):
    var a: Bool
    var b: Inner
    var c: Bool


@fieldwise_init
struct Inner(Movable):
    var a: Bool
    var b: Bool


@fieldwise_init
struct Zero(Movable):
    var a: Bool
    var b: Array[Int, 0]
    var c: Bool


@fieldwise_init
struct Holder(Movable):
    var a: List[Int]
    var b: Bool


@fieldwise_init
struct Byte(TrivialRegisterPassable):
    var a: Bool


def main():
    var a: List[IntBool] = [IntBool(1, True)]
    var b: List[BoolIntBool] = [BoolIntBool(True, 1, True)]
    var c: List[Empty] = [Empty(), Empty(), Empty()]
    var d: List[Outer] = [Outer(True, Inner(True, False), False)]
    var e: List[Zero] = [Zero(True, [], True)]
    var f: List[Holder] = [Holder([1, 2], True)]
    var g: List[Byte] = [Byte(True), Byte(False)]
    print(a.byte_length(), b.byte_length(), c.byte_length(), d.byte_length())
    print(e.byte_length(), f.byte_length(), g.byte_length())
