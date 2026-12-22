def main():
    var o: Optional[Optional[Int]] = Optional[Int](3)
    print(o.value().value())
