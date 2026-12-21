def main():
    var o: Optional[Optional[Int]] = Optional[Int](None)
    print("s")
    print(o.value())
    print(o.value().value())
